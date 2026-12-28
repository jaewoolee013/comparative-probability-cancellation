// Independent certificate checker. Uses only signed ternary codes, event
// permutations, and a prefix tree of signed splits, explicit positive weights
// or zero sums. It never calls the simplex solver or its order generator.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
namespace audit {
#define REQUIRE(x)                                                             \
  do {                                                                         \
    if (!(x)) {                                                                \
      std::fprintf(stderr, "audit failed line %d: %s\n", __LINE__, #x);        \
      std::abort();                                                            \
    }                                                                          \
  } while (0)
using Mask = __uint128_t;
using Perm = std::array<unsigned char, 64>;
using Proof = std::vector<int>;
inline int code(int a, int radix = 3) {
  int out = 0;
  for (int j = 6; j >= 0; j--)
    out = out * radix + ((a >> j) & 1);
  return out;
}
// Independently enumerate all sorted lists of subsets. The old list and its
// translate by the new atom must be merged without changing either internal
// order.
struct Merge {
  int n, k, val[64], sign[729] = {};
  Perm original, next{};
  std::vector<Perm> *out;
  void dfs(int i, int j) {
    if (i == k || j == k) {
      for (int a = i; a < k; a++)
        next[a + j] = original[a];
      for (int a = j; a < k; a++)
        next[a + i] = original[a] + k;
      out->push_back(next);
      return;
    }
    for (int pick : {1, -1}) {
      // +1: next old precedes every remaining translated item
      // -1: next translated precedes every remaining old item
      int undo[32], z = 0;
      bool ok = true;
      for (int a = (pick > 0 ? j : i); a < k; a++) {
        int d = 364 + (pick > 0 ? val[i] - val[a] : val[a] - val[j]);
        if (sign[d] == -pick) {
          ok = false;
          break;
        }
        if (!sign[d]) {
          sign[d] = pick;
          undo[z++] = d;
        }
      }
      if (ok) {
        next[i + j] = pick > 0 ? original[i] : original[j] + k;
        dfs(i + (pick > 0), j + (pick < 0));
      }
      while (z)
        sign[undo[--z]] = 0;
    }
  }
  std::vector<Perm> all(int count) {
    std::vector<Perm> A(1);
    for (n = 1; n <= count; n++) {
      k = 1 << (n - 1);
      std::vector<Perm> B;
      out = &B;
      std::fill_n(sign, 729, 0);
      sign[364] = 1;
      if (n > 1)
        sign[364 + code(k / 2)] = -1;
      for (auto &parent : A) {
        original = parent;
        for (int i = 0; i < k; i++)
          val[i] = code(parent[i]);
        dfs(0, 0);
      }
      A.swap(B);
    }
    std::sort(A.begin(), A.end());
    REQUIRE(std::adjacent_find(A.begin(), A.end()) == A.end());
    return A;
  }
};
// Unit-coefficient short witnesses in dimensions <=6. A width-five answer
// here only means a witness of size five was sufficient.
inline int shortProof(const Perm &perm, int n) {
  int k = 1 << n;
  int list[364], z = 0;
  bool got[729] = {};
  for (int gap = 1; gap < k; gap++)
    for (int i = gap; i < k; i++) {
      int x = perm[i], y = perm[i - gap], d = 364 + code(x) - code(y);
      if (!got[d]) {
        got[d] = true;
        list[z++] = code(x, 7) - code(y, 7);
      }
    }
  REQUIRE(z == (n == 6 ? 364 : 121));
  // In radix seven, a zero sum of <=5 comparisons cannot involve any carries.
  // Store all pair sums; opposite pair or triple gives a zero sum.
  thread_local uint32_t seen[117649] = {};
  thread_local uint32_t tag = 0;
  ++tag;
  REQUIRE(tag != 0);
  for (int i = 0; i < z; i++)
    for (int j = 0; j <= i; j++) {
      int v = list[i] + list[j];
      if (seen[58824 - v] == tag)
        return 4;
      seen[58824 + v] = tag;
    }
  for (int i = 0; i < z; i++)
    for (int j = 0; j <= i; j++)
      for (int t = 0; t <= j; t++) {
        if (seen[58824 - list[i] - list[j] - list[t]] == tag)
          return 5;
      }
  REQUIRE(false);
  return 0;
}
using Count = uint64_t;
struct Totals {
  Count all = 0, strict = 0, bad = 0, leaves = 0, certs = 0;
};
struct Checker {
  Perm order;
  const Proof *proof;
  size_t cursor;
  int get() {
    REQUIRE(cursor < proof->size());
    return (*proof)[cursor++];
  }
  int known[729] = {}, idx[729], from[729], to[729], old[729] = {};
  // d in [-364,364] is indexed by d+364.
  std::vector<int> pred[729], succ[729];
  Mask down[128] = {}, up[128] = {}, universe = 0;
  int active[128], num = 0;
  int labels[129], depth = 0;
  Totals totals;
  void edge(int a, int b) {
    pred[b].push_back(a);
    succ[a].push_back(b);
  }
  void force(int d, int val) {
    if (known[d]) {
      REQUIRE(known[d] == val);
      return;
    }
    known[d] = val;
    for (int u : val == 1 ? pred[d] : succ[d])
      force(u, val);
  }
  void setup(const Perm &p) {
    order = p;
    // Derive implications from neighboring cells of a 64 x 64 matrix,
    // without the generator's coordinate-difference compatibility table.
    int a[64];
    for (int i = 0; i < 64; i++)
      a[i] = code(p[i]);
    for (int i = 0; i < 64; i++)
      for (int j = 0; j < 64; j++) {
        int d = 364 + a[i] - a[j];
        from[d] = p[i];
        to[d] = p[j];
        old[d] = (i > j) - (i < j);
        if (i)
          edge(364 + a[i - 1] - a[j], d);
        if (j)
          edge(d, 364 + a[i] - a[j - 1]);
      }
    force(364, 1);
    force(364 + 243, -1);
    for (int d = 0; d < 729; d++)
      if (!known[d]) {
        REQUIRE(num < 128);
        active[num] = d;
        idx[d] = num++;
      }
    for (int i = 0; i < num; i++) {
      down[i] = up[i] = Mask(1) << i;
      universe |= down[i];
      for (int d : pred[active[i]])
        if (!known[d])
          down[i] |= Mask(1) << idx[d];
    }
    for (int j = 0; j < num; j++)
      for (int i = 0; i < num; i++)
        if ((down[i] >> j) & 1)
          down[i] |= down[j];
    for (int i = 0; i < num; i++)
      for (int j = 0; j < num; j++)
        if ((down[i] >> j) & 1)
          up[j] |= Mask(1) << i;
    for (int i = 0; i < num; i++)
      REQUIRE((up[i] & down[i]) == (Mask(1) << i));
  }
  Count ways(Mask r) const {
    if (!r)
      return 1;
    int k = uint64_t(r) ? __builtin_ctzll(uint64_t(r))
                        : 64 + __builtin_ctzll(uint64_t(r >> 64));
    return ways(r & ~down[k]) + ways(r & ~up[k]);
  }
  bool member(int id, Mask lo, Mask hi) const {
    if (id >= -364 && id <= 364)
      return old[id + 364] > 0;
    int d = 1093 - std::abs(id);
    int s = id > 0 ? 1 : -1;
    if (known[d])
      return known[d] == s;
    return (((s > 0 ? lo : hi) >> idx[d]) & 1) != 0;
  }
  void node(Mask lo, Mask hi) {
    int t = get();
    if (t > 0) { // both complementary branches, positive sign first
      REQUIRE(t >= 365 && t <= 1093 && depth < 128);
      int d = 1093 - t;
      REQUIRE(!known[d]);
      int k = idx[d];
      REQUIRE(!(down[k] & hi) && !(up[k] & lo));
      labels[depth++] = t;
      node(lo | down[k], hi);
      labels[depth - 1] = -t;
      node(lo, hi | up[k]);
      --depth;
    } else if (t == 0) {
      REQUIRE((lo | hi) == universe);
      int sums[64] = {};
      for (int i = 0; i < 6; i++) {
        int a = get();
        REQUIRE(a > 0 && a < 1000000);
        for (int j = 0; j < (1 << i); j++)
          sums[j + (1 << i)] = sums[j] + a;
      }
      int v = get();
      REQUIRE(v > 0 && v < sums[32]);
      for (int i = 1; i < 64; i++)
        REQUIRE(sums[order[i - 1]] < sums[order[i]]);
      for (int j = 0; j < depth; j++) {
        int d = 1093 - std::abs(labels[j]), x = sums[from[d]] - sums[to[d]];
        REQUIRE(labels[j] > 0 ? v > x : v < x);
      }
      ++totals.strict;
      ++totals.all;
      ++totals.leaves;
    } else {
      REQUIRE(t >= -7);
      int64_t z[7] = {};
      for (int j = 0; j < -t; j++) {
        int id = get(), w = get();
        REQUIRE(id >= -1093 && id <= 1093 && id && w > 0);
        REQUIRE(member(id, lo, hi));
        int x = id + 1093;
        for (int k = 0; k < 7; k++) {
          z[k] += int64_t(w) * (x % 3 - 1);
          x /= 3;
        }
      }
      for (auto e : z)
        REQUIRE(e == 0);
      Count m = ways(universe & ~(lo | hi));
      totals.all += m;
      totals.bad += m;
      ++totals.leaves;
      ++totals.certs;
    }
  }
  Totals verify(const Perm &p, const Proof &tree) {
    setup(p);
    proof = &tree;
    cursor = 0;
    node(0, 0);
    REQUIRE(cursor == proof->size());
    return totals;
  }
};
} // namespace audit
