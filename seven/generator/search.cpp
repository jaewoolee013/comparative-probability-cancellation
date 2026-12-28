#include "audit.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
#define CHECK(x)                                                               \
  do {                                                                         \
    if (!(x)) {                                                                \
      fprintf(stderr, "assertion %s:%d: %s\n", __FILE__, __LINE__, #x);        \
      abort();                                                                 \
    }                                                                          \
  } while (0)
constexpr int P[8] = {1, 3, 9, 27, 81, 243, 729, 2187};
constexpr int H = 1093;
struct V {
  int v[8];
  int &operator[](int i) { return v[i]; }
  int operator[](int i) const { return v[i]; }
};
V vec0[2187], *const vec = vec0 + H;
constexpr int M = 364;
int16_t diffs[729][729]; // 0 if impossible or equal
void initialize() {
  for (int i = -H; i <= H; i++) {
    int q = i;
    for (int j = 0; j < 7; j++) {
      int a = (q + 2188) % 3 - 1;
      vec[i][j] = a;
      q = (q - a) / 3;
    }
    CHECK(!q);
  }
  for (int i = -M; i <= M; i++)
    for (int j = -M; j <= M; j++) {
      bool ok = true;
      for (int k = 0; k < 6; k++)
        if (abs(vec[i][k] - vec[j][k]) > 1)
          ok = false;
      if (ok)
        diffs[M + i][M + j] = i - j;
    }
}
struct Order {
  // sign of canonical id +i; 0 unused
  int8_t a[H + 1] = {};
  bool pos(int i) const { return i > 0 ? a[i] > 0 : i < 0 && a[-i] < 0; }
  int orient(int i) const { return a[i] * i; }
};
using Mask = array<u64, 6>;
struct Cut {
  int num, m, D, h;
  int x[365], idx[729]; // optional d, index by d+M; -1 below, -2 above
  Mask down[365], up[365];
  // old coordinates with descending singleton weights. Insert new smallest t.
  void make(int n, const Order &base) {
    m = n - 1;
    D = P[m];
    h = D / 2;
    int s = D / 3;
    int fixed[365], nf = 0;
    num = 0;
    fill(idx + M - h, idx + M + h + 1, -1);
    for (int i = 1; i <= h; i++) {
      int d = base.orient(i);
      if (d == s || base.pos(diffs[M + d][M + s])) {
        fixed[nf++] = d;
        idx[M + d] = -2;
      } else
        x[num++] = d;
    }
    // transitive upward closure of s
    for (int k = 0; k < nf; k++) {
      for (int i = 0; i < num;) {
        int d = x[i];
        if (base.pos(diffs[M + d][M + fixed[k]])) {
          idx[M + d] = -2;
          fixed[nf++] = d;
          x[i] = x[--num];
        } else
          ++i;
      }
    }
#ifdef REVERSE_SPLITS
    if (n == 7)
      reverse(x, x + num);
#endif
    for (int i = 0; i < num; i++) {
      idx[M + x[i]] = i;
      down[i] = {};
      up[i] = {};
      down[i][i / 64] = up[i][i / 64] = u64(1) << (i % 64);
    }
    for (int i = 0; i < num; i++)
      for (int j = 0; j < i; j++) {
        int z = diffs[M + x[i]][M + x[j]];
        if (!z)
          continue;
        int a = i, b = j;
        if (base.pos(z))
          swap(a, b);
        down[b][a / 64] |= u64(1) << (a % 64);
        up[a][b / 64] |= u64(1) << (b % 64);
      }
    int w = (num + 63) / 64;
    for (int k = 0; k < num; k++)
      for (int i = 0; i < num; i++)
        if (down[i][k / 64] >> (k % 64) & 1) {
          for (int l = 0; l < w; l++)
            down[i][l] |= down[k][l];
        }
    for (int i = 0; i < num; i++)
      for (int j = 0; j < num; j++)
        if (down[i][j / 64] >> (j % 64) & 1)
          up[j][i / 64] |= u64(1) << (i % 64);
  }
  Mask all() const {
    Mask a = {};
    for (int i = 0; i < num; i++)
      a[i / 64] |= u64(1) << (i % 64);
    return a;
  }
  int select(const Mask &r) const {
    for (int w = 0; w < 6; w++)
      if (r[w])
        return 64 * w + __builtin_ctzll(r[w]);
    return -1;
  }
  int signedid(int d, const Mask &lo) const {
    int k = idx[M + d];
    bool less = (k < 0) ? k == -1 : ((lo[k / 64] >> (k % 64)) & 1);
    return less ? D - d : d - D;
  }
  template <class F> void enumerate(Mask r, Mask lo, F &f) const {
    int k = select(r);
    if (k < 0) {
      f(lo);
      return;
    }
    Mask a, b, c;
    for (int i = 0; i < 6; i++) {
      a[i] = r[i] & ~down[k][i];
      b[i] = r[i] & ~up[k][i];
      c[i] = lo[i] | down[k][i];
    }
    enumerate(a, c, f);
    enumerate(b, lo, f);
  }
};
struct Base {
  int n;
  int8_t s[M + 1];
  Order order() const {
    Order o;
    copy_n(s, P[n] / 2 + 1, o.a);
    return o;
  }
};
vector<Base> build(int n) {
  if (n == 1) {
    Base b = {1, {0, 1}};
    return {b};
  }
  vector<Base> old = build(n - 1), out;
  Cut c;
  for (auto &b : old) {
    c.make(n, b.order());
    auto add = [&](const Mask &lo) {
      Base t = b;
      t.n = n;
      for (int j = -c.h; j <= c.h; j++)
        t.s[c.D - j] = c.signedid(j, lo) > 0 ? 1 : -1;
      out.push_back(t);
    };
    c.enumerate(c.all(), {}, add);
  }
  return out;
}
template <int N> inline int dot(int id, const V &v) {
  int t = 0;
  for (int j = 0; j < N; j++)
    t += vec[id][j] * v[j];
  return t;
}
template <int N> struct Basis {
  V inv[N]; // rows of adjugate with sign adjusted, B inv = det I
  V p;
  int det, r[N];
  void init(int *row) {
    det = 1;
    for (int i = 0; i < N; i++) {
      r[i] = i;
      row[i] = (i + 1 < N ? P[i] - P[i + 1] : P[i]);
      p[i] = N - i;
      for (int j = 0; j < N; j++)
        inv[i][j] = i <= j;
    }
  }
  V co(int id) const {
    V a = {};
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++)
        a[j] += vec[id][i] * inv[i][j];
    return a;
  }
  // Bland's rule (zero objective dual simplex for Bx>=1)
  // Return 0 for strict feasibility or the number of rows of a positive
  // circuit.
  int solve(const int *row, int len, int &bad, V &coeff, bool last = false) {
    int first = last ? len - 1 : 0;
    for (int iter = 0;; iter++) {
      CHECK(iter < 10000);
      int e = first;
      for (; e < len; e++)
        if (dot<N>(row[e], p) < det)
          break;
      if (e == len)
        return 0;
      first = 0;
      V a = co(row[e]);
      int k = -1;
      for (int j = 0; j < N; j++)
        if (a[j] > 0 && (k == -1 || r[j] < r[k]))
          k = j;
      if (k < 0) {
        bad = row[e];
        coeff = a;
        int w = 1;
        for (int j = 0; j < N; j++)
          w += a[j] < 0;
        return w;
      }
      int d = a[k], q = det - dot<N>(row[e], p);
      for (int i = 0; i < N; i++) {
        int u = inv[i][k];
        p[i] = (p[i] * d + q * u) / det;
        for (int j = 0; j < N; j++)
          if (j != k)
            inv[i][j] = (inv[i][j] * d - u * a[j]) / det;
      }
      r[k] = e;
      det = d;
    }
  }
  void verify(const int *row) const {
    CHECK(det > 0);
    for (int i = 0; i < N; i++) {
      V a = co(row[r[i]]);
      CHECK(dot<N>(row[r[i]], p) == det);
      for (int j = 0; j < N; j++)
        CHECK(a[j] == (j == i ? det : 0));
    }
  }
};
// All actual comparisons are implied by the adjacent differences in the order.
int adjacent(int n, const Order &base, int *row) {
  int sets[128];
  for (int i = 0; i < (1 << n); i++)
    sets[i] = 0;
  for (int i = 1; i < (1 << n); i++)
    sets[i] = sets[i & (i - 1)] + P[__builtin_ctz(i)];
  sort(sets, sets + (1 << n), [&](int a, int b) { return base.pos(b - a); });
  int len = 0;
  for (int i = 1; i < (1 << n); i++) {
    int id = sets[i] - sets[i - 1];
    CHECK(base.pos(id));
    if (find(row, row + len, id) == row + len)
      row[len++] = id;
  }
  return len;
}
template <int N>
int solveBase(const Order &base, Basis<N> &b, int *row, int &len) {
  b.init(row);
  int ad[128], l = adjacent(N, base, ad);
  len = N;
  for (int i = 0; i < l; i++)
    if (find(row, row + N, ad[i]) == row + N)
      row[len++] = ad[i];
  int bad;
  V coeff;
  int w = b.solve(row, len, bad, coeff);
  b.verify(row);
  if (!w)
    for (int i = 1; i <= P[N] / 2; i++)
      CHECK(dot<N>(base.orient(i), b.p) >= b.det);
  return w;
}
struct Results {
  u64 total = 0, rep = 0, c4 = 0, c5 = 0, c6 = 0, c7 = 0, reduced = 0, left = 0;
  void add(const Results &t) {
    total += t.total;
    rep += t.rep;
    c4 += t.c4;
    c5 += t.c5;
    c6 += t.c6;
    c7 += t.c7;
    reduced += t.reduced;
    left += t.left;
  }
  void report(ostream &o) const {
    o << total << "," << rep << "," << c4 << "," << c5 << "," << c6 << "," << c7
      << "," << reduced << "," << left;
  }
};
mutex logging;
audit::Perm permute(const Order &o, int n) {
  audit::Perm p = {};
  for (int i = 0; i < (1 << n); i++)
    p[i] = i;
  sort(p.begin(), p.begin() + (1 << n),
       [&](int i, int j) { return o.pos(audit::code(j) - audit::code(i)); });
  // This permutation will be matched to the independent merge list.
  for (int i = 1; i < (1 << n); i++)
    for (int j = 0; j < i; j++)
      CHECK(o.pos(audit::code(p[i]) - audit::code(p[j])));
  return p;
}
void match(const vector<Base> &v, int n) {
  vector<audit::Perm> a;
  for (auto &b : v)
    a.push_back(permute(b.order(), n));
  sort(a.begin(), a.end());
  audit::Merge merge;
  CHECK(a == merge.all(n));
  cerr << "independent merge verified n=" << n << " count=" << a.size() << "\n";
}
struct Worker {
  Cut c;
  Results res;
  int row[512];
  Order base;
  ofstream *unresolved;
  int seq;
  audit::Proof proof;
  audit::Totals checked;
  int small = 0;
  void zero(const Basis<7> &b, const V &neg, int bad, int y = 0, int num = 0,
            int den = 1) {
    auto pos = proof.size();
    proof.push_back(0);
    auto term = [&](int id, int w) {
      CHECK(w >= 0);
      if (w) {
        proof[pos]--;
        proof.push_back(id);
        proof.push_back(w);
      }
    };
    if (!y) {
      term(bad, b.det);
      for (int j = 0; j < 7; j++)
        term(row[b.r[j]], -neg[j]);
    } else {
      V v = b.co(y);
      term(y, den * b.det);
      term(bad, num * b.det);
      for (int j = 0; j < 7; j++)
        term(row[b.r[j]], -den * v[j] - num * neg[j]);
    }
    CHECK(proof[pos] >= -7 && proof[pos] < 0);
  }
  // A failed pivot yields d*bad + a*B = 0 with a=-neg > 0.
  // If d*y = v*B, set num/den = max(0, v_i/a_i).
  // Repeated maximum removes >=2 of the 8 original rows.
  int obstruction;
  bool tie(const Basis<7> &b, const V &neg, int y) {
    V v = b.co(y);
    int num = 0, den = 1;
    bool repeated = false;
    for (int j = 0; j < 7; j++) {
      int diff = v[j] * den + num * neg[j];
      if (diff > 0) {
        num = v[j];
        den = -neg[j];
        repeated = false;
      } else if (!diff)
        repeated = true;
    }
    if (repeated)
      zero(b, neg, obstruction, y, num, den);
    return repeated;
  }
  bool reduce(const Basis<7> &b, const V &neg, int len) {
    for (int i = len - 1; i >= 0; i--)
      if (tie(b, neg, row[i]))
        return true;
    for (int i = 1; i <= M; i++)
      if (tie(b, neg, base.orient(i)))
        return true;
    return false;
  }
  template <int W> struct Bits {
    u64 z[W];
    int select() const {
      for (int i = 0; i < W; i++)
        if (z[i])
          return i * 64 + __builtin_ctzll(z[i]);
      return -1;
    }
    Bits minus(const Mask &t) const {
      Bits a;
      for (int j = 0; j < W; j++)
        a.z[j] = z[j] & ~t[j];
      return a;
    }
    Bits plus(const Mask &t) const {
      Bits a;
      for (int j = 0; j < W; j++)
        a.z[j] = z[j] | t[j];
      return a;
    }
  };
  template <int W> u64 count(Bits<W> r) {
    int k = r.select();
    if (k < 0)
      return 1;
    return count(r.minus(c.down[k])) + count(r.minus(c.up[k]));
  }
  template <int W>
  void handle8(Bits<W> r, Bits<W> lo, const Basis<7> &b, const V &neg) {
    int k = r.select();
    if (k >= 0) {
      proof.push_back(729 - c.x[k]);
      handle8(r.minus(c.down[k]), lo.plus(c.down[k]), b, neg);
      handle8(r.minus(c.up[k]), lo, b, neg);
      return;
    }
    Mask low = {};
    copy_n(lo.z, W, low.begin());
    for (int j = -M; j <= M; j++)
      if (tie(b, neg, c.signedid(j, low))) {
        ++res.reduced;
        return;
      }
    ++res.left;
    lock_guard<mutex> g(logging);
    *unresolved << seq << " " << low[0] << " " << low[1] << "\n";
  }
  template <int W>
  void branch(Bits<W> r, Bits<W> lo, const Basis<7> &b, int len) {
    int k = r.select();
    if (k < 0) {
      proof.push_back(0);
      for (int i = 0; i < 7; i++)
        proof.push_back(b.p[i]);
      ++res.rep;
      return;
    }
    proof.push_back(729 - c.x[k]);
    for (int f = 0; f < 2; f++) {
      int id = f ? c.x[k] - 729 : 729 - c.x[k];
      auto next = r.minus(f ? c.up[k] : c.down[k]);
      auto nlo = f ? lo : lo.plus(c.down[k]);
      row[len] = id;
      if (dot<7>(id, b.p) >= b.det) {
        branch(next, nlo, b, len + 1);
        continue;
      }
      Basis<7> child = b;
      V neg;
      int bad;
      int w = child.solve(row, len + 1, bad, neg, true);
      if (!w)
        branch(next, nlo, child, len + 1);
      else {
        CHECK(w >= 4 && w <= 8);
        if (w < 8)
          zero(child, neg, bad);
        else
          obstruction = bad;
        switch (w) {
        case 4:
          res.c4 += count(next);
          break;
        case 5:
          res.c5 += count(next);
          break;
        case 6:
          res.c6 += count(next);
          break;
        case 7:
          res.c7 += count(next);
          break;
        case 8:
          if (reduce(child, neg, len + 1))
            res.reduced += count(next);
          else
            handle8(next, nlo, child, neg);
        }
      }
    }
  }
  Results run(const Base &x, int idx) {
    seq = idx;
    res = {};
    checked = {};
    small = 0;
    proof.clear();
    base = x.order();
    int len;
    Basis<6> old;
    int w = solveBase(base, old, row, len);
    auto perm = permute(base, 6);
    if (w)
      small = audit::shortProof(perm, 6);
    c.make(7, base);
    Mask r = c.all();
    if (w) {
      auto visit = [&](const Mask &) { res.total++; };
      c.enumerate(r, {}, visit);
      return res;
    }
    CHECK(c.num <= 128);
    Basis<7> b = {};
    b.det = old.det;
    for (int i = 0; i < 6; i++) {
      b.p[i] = old.p[i];
      b.r[i] = old.r[i];
      for (int j = 0; j < 6; j++)
        b.inv[i][j] = old.inv[i][j];
    }
    b.r[6] = len;
    b.p[6] = b.det;
    b.inv[6][6] = b.det;
    row[len++] = 729;
    row[len++] = 243 - 729;
    V neg;
    int bad;
    CHECK(b.solve(row, len, bad, neg, true) == 0);
    b.verify(row);
    if (c.num <= 64)
      branch(Bits<1>{{r[0]}}, Bits<1>{}, b, len);
    else
      branch(Bits<2>{{r[0], r[1]}}, Bits<2>{}, b, len);
    res.total =
        res.rep + res.c4 + res.c5 + res.c6 + res.c7 + res.reduced + res.left;
    audit::Checker checker;
    checked = checker.verify(perm, proof);
    CHECK(checked.all == res.total && checked.strict == res.rep &&
          res.left == 0);
    return res;
  }
};
#ifndef LIBRARY_ONLY
int main(int argc, char **argv) {
  initialize();
  auto start = chrono::steady_clock::now();
  int threads = argc > 1 ? atoi(argv[1]) : 5;
  int stride = argc > 2 ? atoi(argv[2]) : 1;
  string name = argc > 3 ? argv[3] : "full";
  CHECK(threads >= 1 && threads <= 24 && stride > 0 && stride <= 169444);
  auto five = build(5);
  match(five, 5);
  int s5 = 0;
  for (auto &t : five) {
    Basis<5> b;
    int rows[130], len;
    auto o = t.order();
    if (solveBase(o, b, rows, len))
      CHECK(audit::shortProof(permute(o, 5), 5) == 4);
    else
      ++s5;
  }
  CHECK(five.size() == 546 && s5 == 516);
  cerr << "n=5 strict " << s5 << " width<=4 " << five.size() - s5 << "\n";
  auto base = build(6);
  match(base, 6);
  CHECK(base.size() == 169444);
  vector<Results> out(base.size());
  vector<audit::Totals> cert(base.size());
  vector<int> widths(base.size());
  ofstream leftover(name + "_residual.txt");
  CHECK(leftover.good());
  atomic<int> job(0);
  Results summary;
  vector<thread> pool;
  for (int t = 0; t < threads; t++)
    pool.emplace_back([&] {
      Worker w;
      w.unresolved = &leftover;
      while (true) {
        int first = job.fetch_add(100);
        if (first * stride >= int(base.size()))
          break;
        Results batch;
        for (int j = first; j < first + 100 && j * stride < int(base.size());
             j++) {
          int i = j * stride;
          out[i] = w.run(base[i], i);
          cert[i] = w.checked;
          widths[i] = w.small;
          batch.add(out[i]);
        }
        lock_guard<mutex> lock(logging);
        summary.add(batch);
        if (first % 5000 == 0) {
          cerr << first * stride << " "
               << chrono::duration<double>(chrono::steady_clock::now() - start)
                      .count()
               << "s ";
          summary.report(cerr);
          cerr << "\n";
          leftover.flush();
        }
      }
    });
  for (auto &t : pool)
    t.join();
  leftover.close();
  CHECK(!leftover.fail());
  ofstream csv(name + ".csv");
  csv << "parent,total,strict,first4,first5,first6,first7,reduced8,residual\n";
  for (int i = 0; i < int(base.size()); i += stride) {
    csv << i << ",";
    out[i].report(csv);
    csv << "\n";
  }
  csv.close();
  CHECK(!csv.fail());
  ofstream report(name + "_verified.csv");
  report
      << "parent,width6_bound,orders7,strict7,excluded7,zero_certificates7\n";
  u64 parents[6] = {}, zeros = 0, strict = 0, excluded = 0, inherited = 0;
  for (int i = 0; i < int(base.size()); i += stride) {
    auto &t = cert[i];
    parents[widths[i]]++;
    zeros += t.certs;
    strict += t.strict;
    excluded += t.bad;
    if (widths[i])
      inherited += out[i].total;
    report << i << "," << widths[i] << "," << out[i].total << "," << t.strict
           << "," << t.bad << "," << t.certs << "\n";
  }
  report.close();
  CHECK(!report.fail());
  cerr << "n=6 strict " << parents[0] << " unit4 " << parents[4]
       << " unit5-after-no-unit4 " << parents[5] << "\n";
  cerr << "n=7 strict " << strict << " inherited " << inherited << " excluded "
       << excluded << " certificates " << zeros << "\n";
  CHECK(strict + inherited + excluded == summary.total &&
        strict == summary.rep);
  if (stride == 1)
    CHECK(parents[0] == 124187 && parents[4] == 44987 && parents[5] == 270);
  cerr << "DONE "
       << chrono::duration<double>(chrono::steady_clock::now() - start).count()
       << "s ";
  summary.report(cerr);
  cerr << "\n";
  if (stride == 1) {
    CHECK(summary.total == 560043206);
    CHECK(summary.rep == 214580603);
  }
}
#endif
