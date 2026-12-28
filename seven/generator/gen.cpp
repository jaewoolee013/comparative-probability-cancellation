// Certificate generator for the kernel check of `Cover init` (untrusted: Lean
// re-checks everything). Usage: gen OUTDIR [moduleWeight=60000]
// [chunkWeight=1500] [jobBudget=4000] A direction x in {-1,0,1}^7 has code sum
// (x_i+1) 3^i in 0..2186; code 1093 is zero. Certificate tokens: 0 p0..p6 =
// close by a nonnegative weight; 1 z L R = split on the sign of z; 2 x = add x
// to every known direction; 3 z d n (x c)*n = d z is a positive combination; 4
// k = subproblem k.
#define LIBRARY_ONLY
#include "search.cpp"
#include <bitset>
#include <cmath>
#include <deque>
#include <functional>
#include <map>
#include <numeric>
#include <sstream>
#include <unordered_map>
typedef bitset<2187> BS;
static int16_t sm[2187][2187]; // code of the sum, or -1
chrono::steady_clock::time_point T0;
double el() {
  return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}
struct St {
  BS s;
  vector<short> e;
  bool bad = false;
  bool add(int x) { // closure under sums
    if (s[x])
      return true;
    if (s[2186 - x]) {
      bad = true;
      return false;
    }
    size_t h = e.size();
    s[x] = 1;
    e.push_back(x);
    for (; h < e.size(); h++) {
      int a = e[h];
      const int16_t *t = sm[a];
      for (size_t j = 0; j <= h; j++) {
        int c = t[e[j]];
        if (c >= 0 && !s[c]) {
          if (s[2186 - c]) {
            bad = true;
            return false;
          }
          s[c] = 1;
          e.push_back(c);
        }
      }
    }
    return true;
  }
};
void setup() {
  initialize();
  for (int a = 0; a < 2187; a++)
    for (int b = 0; b < 2187; b++) {
      int id = a + b - 2186;
      bool ok = id != 0 && abs(id) <= 1093 && a != 1093 && b != 1093;
      if (ok)
        for (int k = 0; k < 7; k++)
          if (abs(vec[a - 1093][k] + vec[b - 1093][k]) > 1)
            ok = false;
      sm[a][b] = ok ? id + 1093 : -1;
    }
}
enum { SPLIT, STAR, STUCK };
const long WM_RAY = 200; // tie-breaking weight in the choice of the target ray
typedef array<int, 7> R7;
struct RH {
  size_t operator()(const R7 &a) const {
    uint64_t h = 1469598103934665603ULL;
    for (int x : a) {
      h = (h ^ (uint64_t)(x + 100000)) * 1099511628211ULL;
      h ^= h >> 31;
    }
    return h;
  }
};
struct RI {
  BS pos, neg;
  long w;
};
thread_local unordered_map<R7, RI, RH> rc;
const RI &info(const R7 &p) {
  auto it = rc.find(p);
  if (it != rc.end())
    return it->second;
  if (rc.size() > 400000)
    rc.clear();
  RI r;
  r.w = 0;
  for (int x : p)
    r.w = max(r.w, (long)abs(x));
  static thread_local int d[2187];
  for (int i = 0; i < 2187; i++) {
    d[i] = 0;
    for (int j = 0; j < 7; j++)
      d[i] += vec0[i].v[j] * p[j];
  }
  for (int i = 0; i < 2187; i++) {
    if (d[i] > 0)
      r.pos[i] = 1;
    else if (d[i] < 0)
      r.neg[i] = 1;
  }
  return rc.emplace(p, r).first->second;
}
struct N3 {
  St st;
  vector<R7> rays;
  vector<short> cons;
}; // cons: constraint ids generating
inline int dt(int i, const R7 &p) {
  int d = 0;
  for (int j = 0; j < 7; j++)
    d += vec0[i].v[j] * p[j];
  return d;
}
// double description cut; false if no strictly feasible point
bool cut(N3 &n, int z) {
  vector<R7> P0, N0, Z;
  for (auto &r : n.rays) {
    int d = dt(z, r);
    (d > 0 ? P0 : d < 0 ? N0 : Z).push_back(r);
  }
  if (P0.empty())
    return false;
  n.cons.push_back(z);
  if (N0.empty())
    return true;
  size_t m = n.cons.size() - 1;
  typedef bitset<192> CB;
  CHECK(m < 192);
  auto zs = [&](const R7 &r) {
    CB b;
    for (size_t i = 0; i < m; i++)
      if (!dt(n.cons[i], r))
        b[i] = 1;
    return b;
  };
  vector<CB> zp, zn, all;
  for (auto &r : P0)
    zp.push_back(zs(r));
  for (auto &r : N0)
    zn.push_back(zs(r));
  all = zp;
  all.insert(all.end(), zn.begin(), zn.end());
  for (auto &r : Z)
    all.push_back(zs(r));
  vector<R7> out = P0;
  out.insert(out.end(), Z.begin(), Z.end());
  for (size_t a = 0; a < P0.size(); a++)
    for (size_t b = 0; b < N0.size(); b++) {
      CB c = zp[a] & zn[b];
      if (c.count() < 5)
        continue;
      int k = 0;
      for (auto &q : all)
        if ((q & c) == c && ++k > 2)
          break;
      if (k > 2)
        continue;
      long da = dt(z, P0[a]), db = -dt(z, N0[b]);
      R7 r;
      long g = 0;
      long t[7];
      for (int j = 0; j < 7; j++) {
        t[j] = da * N0[b][j] + db * P0[a][j];
        g = std::gcd(g, labs(t[j]));
      }
      for (int j = 0; j < 7; j++)
        r[j] = t[j] / g;
      out.push_back(r);
    }
  n.rays.swap(out);
  // drop redundant constraints
  if (n.cons.size() > 60) {
    vector<short> k;
    for (short c : n.cons) {
      int q = 0;
      for (auto &r : n.rays)
        if (!dt(c, r))
          q++;
      if (q >= 6)
        k.push_back(c);
    }
    n.cons.swap(k);
  }
  return true;
}
N3 root3() {
  N3 n;
  for (int i = 0; i < 7; i++) {
    n.st.add(1093 + P[i]);
    if (i)
      n.st.add(1093 + P[i - 1] - P[i]);
  }
  for (int i = 0; i < 7; i++) {
    R7 r;
    for (int j = 0; j < 7; j++)
      r[j] = j <= i;
    n.rays.push_back(r);
    n.cons.push_back(i < 6 ? 1093 + P[i] - P[i + 1] : 1093 + P[6]);
  }
  return n;
}
int pickz3(const St &st, const R7 &r, const RI &I, St *out, int &cover) {
  BS m = I.pos & ~st.s;
  int z = -1;
  cover = -1;
  vector<pair<int, int>> cand;
  for (int i = 0; i < 2187; ++i) if (m.test(i))
    cand.push_back({dt(i, r), i});
  int k = cand.size();
  sort(cand.begin(), cand.end());
  St bt;
  for (int q = 0; q < k; q++) {
    St t = st;
    if (!t.add(cand[q].second)) {
      z = cand[q].second;
      cover = 9999;
      break;
    }
    int sc = (t.s & m).count();
    if (sc > cover) {
      cover = sc;
      z = cand[q].second;
      if (out)
        bt = std::move(t);
    }
  }
  if (out)
    *out = std::move(bt);
  return z;
}
struct Cert {
  int d;
  vector<pair<int, int>> t;
};
struct Op {
  int k;
  int x;
  Cert c;
}; // k=0 step x ; k=1 cone x with cert
struct Stat {
  long split = 0, star = 0, step = 0, cone = 0, terms = 0, fail8 = 0, maxco = 0,
       maxp = 0, half = 0, maxsum = 0;
  double w = 0;
  void add(const Stat &o) {
    split += o.split;
    star += o.star;
    step += o.step;
    cone += o.cone;
    terms += o.terms;
    fail8 += o.fail8;
    maxco = max(maxco, o.maxco);
    maxp = max(maxp, o.maxp);
    half += o.half;
    maxsum = max(maxsum, o.maxsum);
    w += o.w;
  }
};
thread_local Stat G;
struct S5 {
  BS s;
  vector<short> e;
};
// apply step x
int stepGain(const S5 &S, int x, const BS *target) {
  int g = 0;
  const int16_t *t = sm[x];
  for (short y : S.e) {
    int c = t[y];
    if (c >= 0 && !S.s[c] && (!target || (*target)[c]))
      g++;
  }
  return g;
}
void doStep(S5 &S, int x) {
  const int16_t *t = sm[x];
  size_t n = S.e.size();
  for (size_t i = 0; i < n; i++) {
    int c = t[S.e[i]];
    if (c >= 0 && !S.s[c]) {
      S.s[c] = 1;
      S.e.push_back(c);
    }
  }
}
// close S (which was closed before index h) ; emits ops ; if target given stop
// once target covered. Returns false on contradiction (cannot happen if LP
// feasible)
bool closeS(S5 &S, size_t h, vector<Op> &ops, const BS *target) {
  while (true) {
    if (target && (*target & ~S.s).none())
      return true;
    int bg = 0, bx = -1;
    for (size_t i = h; i < S.e.size(); i++) {
      int g = stepGain(S, S.e[i], target);
      if (g > bg) {
        bg = g;
        bx = S.e[i];
      }
    }
    if (bx < 0) {
      if (!target)
        return true; // fall back to all
      for (size_t i = h; i < S.e.size(); i++) {
        int g = stepGain(S, S.e[i], nullptr);
        if (g > bg) {
          bg = g;
          bx = S.e[i];
        }
      }
      if (bx < 0)
        return true;
    }
    ops.push_back({0, bx, {}});
    G.step++;
    doStep(S, bx);
  }
}
struct LPS {
  int row[2300], len;
  Basis<7> b;
};
void lpInit(LPS &L, const S5 &S) {
  L.b.init(L.row);
  L.len = 7;
  static thread_local BS u;
  u.reset();
  for (int i = 0; i < 7; i++)
    u[L.row[i] + 1093] = 1;
  for (short x : S.e)
    if (!u[x])
      L.row[L.len++] = x - 1093;
  int bad;
  V neg;
  int w = L.b.solve(L.row, L.len, bad, neg);
  CHECK(!w);
}
bool coneCert(LPS &L, const S5 &S, int z, Cert &out) { // z code in cone(S)
  // half sums
  {
    for (short x : S.e) {
      int y = -1; /* y=2z-x */
      bool ok = true;
      int id = 0;
      for (int k = 6; k >= 0; k--) {
        int v = 2 * vec0[z].v[k] - vec0[x].v[k];
        if (abs(v) > 1) {
          ok = false;
          break;
        }
        id = id * 3 + v;
      }
      if (!ok || !id)
        continue;
      y = id + 1093;
      if (y != x && S.s[y]) {
        out.d = 2;
        out.t = {{x, 1}, {y, 1}};
        G.half++;
        return true;
      }
    }
  }
  Basis<7> c = L.b;
  int bad;
  V neg;
  L.row[L.len] = 1093 - z;
  int w = c.solve(L.row, L.len + 1, bad, neg, true);
  CHECK(w);
  auto emit = [&](int y, long num, long den) {
    map<int, long> m;
    V v = {};
    if (y)
      v = c.co(y);
    if (y)
      m[y] += den * c.det;
    m[bad] += (y ? num : 1) * c.det;
    for (int j = 0; j < 7; j++) {
      long t = y ? -den * v[j] - num * neg[j] : -neg[j];
      CHECK(t >= 0);
      m[L.row[c.r[j]]] += t;
    }
    long g = 0;
    for (auto &q : m)
      g = std::gcd(g, q.second);
    out.t.clear();
    out.d = 0;
    for (auto &q : m)
      if (q.second) {
        long t = q.second / g;
        G.maxco = max(G.maxco, t);
        if (q.first == 1093 - z)
          out.d = t;
        else
          out.t.push_back({q.first + 1093, (int)t});
      }
    CHECK(out.d > 0 && out.t.size() <= 6);
    long s = out.d;
    for (auto &q : out.t)
      s += q.second;
    G.maxsum = max(G.maxsum, s);
    int chk[7] = {};
    for (auto &q : out.t) {
      CHECK(S.s[q.first]);
      for (int k = 0; k < 7; k++)
        chk[k] += q.second * vec0[q.first].v[k];
    }
    for (int k = 0; k < 7; k++)
      CHECK(chk[k] == out.d * vec0[z].v[k]);
  };
  if (w <= 7) {
    emit(0, 0, 1);
    return true;
  }
  auto tie = [&](int y, long &num, long &den) {
    V v = c.co(y);
    num = 0;
    den = 1;
    bool rep = false;
    for (int j = 0; j < 7; j++) {
      long d = v[j] * den + num * neg[j];
      if (d > 0) {
        num = v[j];
        den = -neg[j];
        rep = false;
      } else if (!d)
        rep = true;
    }
    return rep;
  };
  for (short y : S.e) {
    long n, d;
    if (y + z != 2186 && tie(y - 1093, n, d)) {
      emit(y - 1093, n, d);
      return true;
    }
  }
  G.fail8++;
  return false;
}
struct Node5 {
  int kind;
  vector<Op> ops;
  R7 p;
  int z = 0;
  int l = -1, r = -1;
};
struct Q5 {
  S5 S;
  vector<R7> rays;
  vector<short> cons;
};
bool cut5(Q5 &q, int z) {
  N3 n;
  n.rays.swap(q.rays);
  n.cons.swap(q.cons);
  bool ok = cut(n, z);
  q.rays.swap(n.rays);
  q.cons.swap(n.cons);
  return ok;
}
// process node after S got new elements from index h. decides star or split
// returns STAR/SPLIT/STUCK
BS implied(const Q5 &q) {
  BS b;
  b.set();
  for (auto &r : q.rays)
    b &= ~info(r).neg;
  b[1093] = 0;
  return b;
}
int process(Q5 &q, size_t h, Node5 &N) {
  S5 &S = q.S;
  BS full = implied(q);
  // is some ray a star? cone(S)⊇Pos(p)
  const R7 *best = nullptr;
  long bw = 1e18;
  for (auto &r : q.rays) {
    auto &I = info(r);
    if ((I.pos & ~full).none() && I.w < bw) {
      best = &r;
      bw = I.w;
    }
  }
  BS target;
  bool star = false;
  if (best) {
    target = info(*best).pos;
    star = true;
    N.p = *best;
  }
  while (true) {
    closeS(S, h, N.ops, star ? &target : nullptr);
    BS miss = (star ? target : full) & ~S.s;
    if (miss.none())
      break;
    // cone adds
    LPS *L = nullptr;
    static thread_local LPS LL;
    lpInit(LL, S);
    L = &LL;
    bool any = false;
    h = S.e.size();
    // choose the missing element having shortest certificate
    Cert bc;
    int bz = -1;
    int cnt = 0;
    for (int i = 0; i < 2187; ++i) if (miss.test(i)) {
      Cert c;
      if (coneCert(*L, S, i, c)) {
        if (bz < 0 || c.t.size() < bc.t.size()) {
          bz = i;
          bc = c;
        }
        if (bc.t.size() == 2 || ++cnt > 8)
          break;
      }
    }
    if (bz >= 0) {
      any = true;
      G.cone++;
      G.terms += bc.t.size();
      N.ops.push_back({1, bz, bc});
      S.s[bz] = 1;
      S.e.push_back(bz);
    }
    if (!any)
      return STUCK;
  }
  if (star) {
    G.star++;
    N.kind = STAR;
    for (int x : N.p)
      G.maxp = max(G.maxp, (long)x);
    return STAR;
  }
  vector<pair<long, int>> bs;
  for (size_t i = 0; i < q.rays.size(); i++) {
    auto &I = info(q.rays[i]);
    long m = (I.pos & ~S.s).count();
    bs.push_back({m * WM_RAY + min(I.w, WM_RAY - 1), i});
  }
  auto b = *min_element(bs.begin(), bs.end());
  St st;
  st.s = S.s;
  st.e = S.e;
  int c;
  const R7 ray = q.rays[b.second];
  N.z = pickz3(st, ray, info(ray), nullptr, c);
  N.kind = SPLIT;
  G.split++;
  return SPLIT;
}
Q5 root5() {
  N3 n = root3();
  Q5 q;
  q.S.s = n.st.s;
  q.S.e = n.st.e;
  q.rays = n.rays;
  q.cons = n.cons;
  return q;
}
struct Tree {
  vector<Node5> n;
  vector<pair<int, int>> cl, cr;
};
struct Tk {
  Q5 q;
  size_t h;
  int d;
};
struct Job {
  Tk t;
  int id;
};
deque<Tree> done_;
deque<Job> jobs;
mutex qm;
int working = 0;
double fracDone = 0;
int newJob(Tk &&t) {
  lock_guard<mutex> l(qm);
  int id = done_.size();
  done_.emplace_back();
  jobs.push_back({move(t), id});
  return id;
}
struct Pend {
  Tk t;
  int par, side;
};
// depth-first search with a node budget; leftovers become new jobs
void runJob(Tk t, int id, size_t budget, double &fr) {
  Tree T;
  vector<Pend> st;
  st.push_back({move(t), -1, 0});
  while (!st.empty()) {
    Pend p = move(st.back());
    st.pop_back();
    if (T.n.size() >= budget) {
      int j = newJob(move(p.t));
      (p.side ? T.cr : T.cl)[p.par] = {j, 0};
      continue;
    }
    Node5 N;
    int a = process(p.t.q, p.t.h, N);
    CHECK(a != STUCK);
    int me = T.n.size();
    T.n.push_back(move(N));
    T.cl.push_back({-1, -1});
    T.cr.push_back({-1, -1});
    if (p.par >= 0)
      (p.side ? T.cr : T.cl)[p.par] = {id, me};
    if (a == STAR) {
      fr += ldexp(1.0, -p.t.d);
      continue;
    }
    int z = T.n[me].z;
    for (int s = 1; s >= 0; s--) {
      Tk c = s ? p.t : move(p.t);
      int y = s ? 2186 - z : z;
      c.h = c.q.S.e.size();
      c.d++;
      CHECK(!c.q.S.s[y]);
      c.q.S.s[y] = 1;
      c.q.S.e.push_back(y);
      CHECK(cut5(c.q, y));
      st.push_back({move(c), me, s});
    }
  }
  lock_guard<mutex> l(qm);
  done_[id] = move(T);
}
double ownW(const Node5 &N) {
  double w = N.kind == STAR ? 4 : 2;
  for (auto &o : N.ops)
    w += o.k ? 3 : 1.5;
  return w;
}
int main(int c, char **v) {
  CHECK(c > 1);
  string dir = v[1];
  double WM = c > 2 ? atof(v[2]) : 60000, WC = c > 3 ? atof(v[3]) : 1500;
  setup();
  T0 = chrono::steady_clock::now();
  Q5 r = root5();
  r.S = S5();
  for (int i = 0; i < 7; i++) {
    for (int x : {1093 + P[i], i ? 1093 + P[i - 1] - P[i] : -1})
      if (x >= 0) {
        r.S.s[x] = 1;
        r.S.e.push_back(x);
      }
  }
  size_t budget = atol(c > 4 ? v[4] : "4000");
  newJob({r, 0, 0});
  Stat A = G;
  vector<thread> th;
  double last = 0;
  for (int k = 0; k < 4; k++)
    th.emplace_back([&] {
      G = Stat();
      while (true) {
        Job j;
        {
          unique_lock<mutex> l(qm);
          if (jobs.empty()) {
            if (!working)
              break;
            l.unlock();
            this_thread::sleep_for(chrono::milliseconds(5));
            continue;
          }
          j = move(jobs.back());
          jobs.pop_back();
          working++;
        }
        double fr = 0;
        runJob(move(j.t), j.id, budget, fr);
        lock_guard<mutex> l(qm);
        working--;
        fracDone += fr;
        if (el() - last > 10) {
          last = el();
          fprintf(stderr, "trees %zu queue %zu closed-measure %.6f t %.0f\n",
                  done_.size(), jobs.size(), fracDone, last);
        }
      }
      lock_guard<mutex> l(qm);
      A.add(G);
    });
  for (auto &t : th)
    t.join();
  fprintf(stderr,
          "TOTAL split %ld star %ld steps %ld cones %ld terms %ld fail8 %ld "
          "maxcoef %ld maxsum %ld maxp %ld closed-measure %.12f t %.1f\n",
          A.split, A.star, A.step, A.cone, A.terms, A.fail8, A.maxco, A.maxsum,
          A.maxp, fracDone, el());
  CHECK(2 * A.maxsum <= 1023);
  typedef pair<int, int> Ref;
  auto nd = [&](Ref r) -> const Node5 & { return done_[r.first].n[r.second]; };
  auto kids = [&](Ref r) {
    return make_pair(done_[r.first].cl[r.second], done_[r.first].cr[r.second]);
  };
  // children always live later in the same tree or in a tree with a larger
  // number
  vector<vector<double>> W(done_.size());
  for (int t = done_.size() - 1; t >= 0; t--) {
    auto &n = done_[t].n;
    W[t].resize(n.size());
    for (int i = n.size() - 1; i >= 0; i--) {
      double w = ownW(n[i]);
      if (n[i].kind == SPLIT) {
        auto k = kids({t, i});
        CHECK(k.first > make_pair(t, i) && k.second > make_pair(t, i));
        w += W[k.first.first][k.first.second] +
             W[k.second.first][k.second.second];
      }
      W[t][i] = w;
    }
  }
  auto wt = [&](Ref r) -> double { return W[r.first][r.second]; };
  auto hex = [&](const BS &b) {
    string s;
    int n = (2187 + 3) / 4;
    for (int i = n - 1; i >= 0; i--) {
      int d = 0;
      for (int j = 0; j < 4; j++)
        if (4 * i + j < 2187 && b[4 * i + j])
          d |= 1 << j;
      s += "0123456789abcdef"[d];
    }
    return s;
  };
  auto ops = [&](ostream &o, const Node5 &N, S5 &S) {
    for (auto &p : N.ops) {
      if (!p.k) {
        o << "2 " << p.x << " ";
        doStep(S, p.x);
      } else {
        o << "3 " << p.x << " " << p.c.d << " " << p.c.t.size() << " ";
        for (auto &q : p.c.t)
          o << q.first << " " << q.second << " ";
        if (!S.s[p.x]) {
          S.s[p.x] = 1;
          S.e.push_back(p.x);
        }
      }
    }
  };
  auto starOut = [&](ostream &o, const Node5 &N) {
    int s = 0;
    o << "0 ";
    for (int x : N.p) {
      CHECK(x >= 0);
      s += x;
      o << x << " ";
    }
    CHECK(s <= 511 && N.p[0] > 0);
  };
  function<void(ostream &, Ref, S5 &)> flat = [&](ostream &o, Ref r, S5 &S) {
    auto &N = nd(r);
    ops(o, N, S);
    if (N.kind == STAR) {
      starOut(o, N);
      return;
    }
    o << "1 " << N.z << " ";
    auto k = kids(r);
    S5 a = S;
    a.s[N.z] = 1;
    a.e.push_back(N.z);
    flat(o, k.first, a);
    a = S;
    a.s[2186 - N.z] = 1;
    a.e.push_back(2186 - N.z);
    flat(o, k.second, a);
  };
  struct Hole {
    Ref r;
    S5 S;
  };
  function<void(ostream &, Ref, S5 &, double, vector<Hole> &)> part =
      [&](ostream &o, Ref r, S5 &S, double lim, vector<Hole> &H) {
        if (wt(r) <= lim) {
          o << "4 " << H.size() << " ";
          H.push_back({r, S});
          return;
        }
        auto &N = nd(r);
        ops(o, N, S);
        if (N.kind == STAR) {
          starOut(o, N);
          return;
        }
        o << "1 " << N.z << " ";
        auto k = kids(r);
        S5 a = S;
        a.s[N.z] = 1;
        a.e.push_back(N.z);
        part(o, k.first, a, lim, H);
        a = S;
        a.s[2186 - N.z] = 1;
        a.e.push_back(2186 - N.z);
        part(o, k.second, a, lim, H);
      };
  Q5 rr = root5();
  rr.S = S5();
  for (int i = 0; i < 7; i++)
    for (int x : {1093 + P[i], i ? 1093 + P[i - 1] - P[i] : -1})
      if (x >= 0) {
        rr.S.s[x] = 1;
        rr.S.e.push_back(x);
      }
  auto openTree = [&](const string &f, Ref root, S5 S0, double lim,
                      vector<Hole> &H) {
    ostringstream o;
    S5 S = S0;
    part(o, root, S, lim, H);
    return o.str();
  };
  vector<Hole> mods;
  string tt = openTree("", Ref{0, 0}, rr.S, WM, mods);
  {
    ofstream f(dir + "/top.txt");
    f << mods.size() << "\n";
    for (auto &h : mods)
      f << hex(h.S.s) << "\n";
    f << hex(rr.S.s) << "\n" << tt << "\n";
    CHECK(f.good());
  }
  atomic<size_t> mi(0);
  atomic<long> chunks(0);
  vector<thread> t2;
  for (int k = 0; k < 4; k++)
    t2.emplace_back([&] {
      size_t i;
      while ((i = mi++) < mods.size()) {
        vector<Hole> H;
        string mid = openTree("", mods[i].r, mods[i].S, WC, H);
        chunks += H.size();
        ofstream f(dir + "/m" + to_string(i) + ".txt");
        f << H.size() << "\n";
        for (auto &h : H) {
          f << hex(h.S.s) << "\n";
          S5 S = h.S;
          ostringstream o;
          flat(o, h.r, S);
          f << o.str() << "\n";
        }
        f << hex(mods[i].S.s) << "\n" << mid << "\n";
        f.close();
        CHECK(!f.fail());
      }
    });
  for (auto &t : t2)
    t.join();
  fprintf(stderr, "modules %zu chunks %ld weight %.4g t %.1f\n", mods.size(),
          chunks.load(), wt(Ref{0, 0}), el());
}
