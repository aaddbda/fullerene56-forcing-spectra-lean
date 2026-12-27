// High-throughput exact forcing spectrum, anti-forcing spectrum, Clar/Fries,
// facial frame cover, frame packing, and complete forcing solver for (5,6)-fullerenes.
// Reads binary planar_code dual triangulations from `buckygen -d <f>` (f = n/2 + 2)
// or primal cubic planar graphs if --primal is passed.
// Supports n <= 84 (m = 3n/2 <= 126 edges in unsigned __int128).
//
// Compile:
//   g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror fullerene_forcing.cpp -o fullerene_forcing

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using U = unsigned __int128;

namespace {

constexpr int MAX_N = 84;
constexpr int MAX_M = 126;

inline int popcount128(U x) {
  uint64_t lo = static_cast<uint64_t>(x);
  uint64_t hi = static_cast<uint64_t>(x >> 64);
  return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

inline int ctz128(U x) {
  uint64_t lo = static_cast<uint64_t>(x);
  if (lo) return __builtin_ctzll(lo);
  return 64 + __builtin_ctzll(static_cast<uint64_t>(x >> 64));
}

inline U bit128(int i) { return static_cast<U>(1) << i; }

struct U128Hash {
  size_t operator()(U x) const noexcept {
    uint64_t lo = static_cast<uint64_t>(x);
    uint64_t hi = static_cast<uint64_t>(x >> 64);
    lo ^= lo >> 30;
    lo *= 0xbf58476d1ce4e5b9ULL;
    lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
    lo ^= lo >> 27;
    lo *= 0x94d049bb133111ebULL;
    return static_cast<size_t>(lo ^ (lo >> 31));
  }
};

struct RawGraph {
  int n = 0;
  std::vector<std::vector<int>> adj;
};

bool read_planar_code_header(FILE *fp) {
  int c = fgetc(fp);
  if (c == EOF) return false;
  if (c == '>') {
    char buf[16];
    buf[0] = static_cast<char>(c);
    size_t got = fread(buf + 1, 1, 14, fp);
    if (got != 14 || std::memcmp(buf, ">>planar_code<<", 15) != 0) {
      std::cerr << "Invalid planar_code header\n";
      return false;
    }
    return true;
  }
  ungetc(c, fp);
  return true;
}

bool read_next_planar_code(FILE *fp, RawGraph &g) {
  int c = fgetc(fp);
  if (c == EOF) return false;
  bool two_bytes = false;
  int n = c;
  if (n == 0) {
    int hi = fgetc(fp);
    int lo = fgetc(fp);
    if (hi == EOF || lo == EOF) return false;
    n = (hi << 8) | lo;
    two_bytes = true;
  }
  g.n = n;
  g.adj.assign(n, {});
  for (int u = 0; u < n; ++u) {
    while (true) {
      int v;
      if (!two_bytes) {
        v = fgetc(fp);
        if (v == EOF) return false;
      } else {
        int hi = fgetc(fp);
        int lo = fgetc(fp);
        if (hi == EOF || lo == EOF) return false;
        v = (hi << 8) | lo;
      }
      if (v == 0) break;
      g.adj[u].push_back(v - 1);
    }
  }
  return true;
}

// Convert a planar triangulation dual to its cubic primal rotation system.
RawGraph dual_to_primal(const RawGraph &dg) {
  int t = dg.n;
  std::vector<std::vector<int>> edge_tri(t);
  for (int u = 0; u < t; ++u) edge_tri[u].assign(dg.adj[u].size(), -1);
  auto find_idx = [&](int u, int v) -> int {
    const auto &nb = dg.adj[u];
    for (size_t i = 0; i < nb.size(); ++i)
      if (nb[i] == v) return static_cast<int>(i);
    assert(false);
    return -1;
  };
  struct TriEdge { int u, v; };
  std::vector<std::array<TriEdge, 3>> tris;
  for (int u0 = 0; u0 < t; ++u0) {
    for (size_t i0 = 0; i0 < dg.adj[u0].size(); ++i0) {
      if (edge_tri[u0][i0] != -1) continue;
      int cu = u0, ci = static_cast<int>(i0);
      std::vector<TriEdge> f;
      while (edge_tri[cu][ci] == -1) {
        int cv = dg.adj[cu][ci];
        edge_tri[cu][ci] = static_cast<int>(tris.size());
        f.push_back({cu, cv});
        int back = find_idx(cv, cu);
        int deg = static_cast<int>(dg.adj[cv].size());
        ci = (back - 1 + deg) % deg;
        cu = cv;
      }
      assert(f.size() == 3);
      tris.push_back({f[0], f[1], f[2]});
    }
  }
  int n = static_cast<int>(tris.size());
  assert(n == 2 * t - 4);
  RawGraph pg;
  pg.n = n;
  pg.adj.assign(n, {});
  for (int tid = 0; tid < n; ++tid) {
    for (int k = 0; k < 3; ++k) {
      int u = tris[tid][k].u;
      int v = tris[tid][k].v;
      int rev_i = find_idx(v, u);
      int opp = edge_tri[v][rev_i];
      pg.adj[tid].push_back(opp);
    }
  }
  return pg;
}

std::string format_spec(const std::map<int, uint64_t> &hist, bool &continuous, std::string &gaps) {
  std::ostringstream oss;
  std::ostringstream goss;
  continuous = true;
  int prev = -1;
  bool first = true, gfirst = true;
  for (const auto &[k, cnt] : hist) {
    if (!first) oss << ';';
    first = false;
    oss << k << ':' << cnt;
    if (prev != -1 && k > prev + 1) {
      continuous = false;
      for (int g = prev + 1; g < k; ++g) {
        if (!gfirst) goss << ';';
        gfirst = false;
        goss << g;
      }
    }
    prev = k;
  }
  gaps = gfirst ? "-" : goss.str();
  return oss.str();
}

struct CageResult {
  int id = 0;
  int n = 0;
  int e55 = 0;
  uint64_t pm_count = 0;
  int cl = 0;
  int fr = 0;
  int tface = 0;
  int nu_fr = -1;
  int cf = -1;
  int gf = -1;
  int f_min = 0, f_max = 0;
  int af_min = 0, af_max = 0;
  bool f_cont = true, af_cont = true;
  std::string f_gaps = "-", af_gaps = "-";
  std::string f_hist, af_hist;
  int min_frames = 0;
};

struct CageSolver {
  int n = 0, m = 0, e55 = 0;
  std::vector<std::vector<int>> adj;
  std::vector<std::pair<int, int>> edges;
  std::vector<std::array<int, 3>> v_edges;
  std::vector<std::array<int, 3>> v_nbrs;
  std::vector<std::vector<int>> faces;
  std::vector<int> e_face_l, e_face_r;
  std::vector<std::pair<U, U>> hex_frames;
  std::vector<U> hex_vmasks;
  std::vector<U> pms;
  std::vector<std::vector<int>> eid;

  // Build graph structure from cubic primal rotation system.
  void init(const RawGraph &pg) {
    n = pg.n;
    assert(n <= MAX_N && n % 2 == 0 && n >= 20);
    adj = pg.adj;
    eid.assign(n, std::vector<int>(n, -1));
    v_edges.assign(n, {-1, -1, -1});
    v_nbrs.assign(n, {-1, -1, -1});
    for (int u = 0; u < n; ++u) {
      assert(adj[u].size() == 3);
      for (int k = 0; k < 3; ++k) {
        int v = adj[u][k];
        assert(v != u);
        v_nbrs[u][k] = v;
        if (eid[u][v] == -1) {
          int id = static_cast<int>(edges.size());
          eid[u][v] = eid[v][u] = id;
          edges.emplace_back(std::min(u, v), std::max(u, v));
        }
        v_edges[u][k] = eid[u][v];
      }
    }
    m = static_cast<int>(edges.size());
    assert(m == 3 * n / 2 && m <= MAX_M);

    // Extract faces from planar rotation system.
    std::vector<std::vector<int>> dir_face(n, std::vector<int>(3, -1));
    auto find_k = [&](int u, int v) -> int {
      for (int k = 0; k < 3; ++k)
        if (adj[u][k] == v) return k;
      assert(false);
      return -1;
    };
    int c5 = 0, c6 = 0;
    for (int u0 = 0; u0 < n; ++u0) {
      for (int k0 = 0; k0 < 3; ++k0) {
        if (dir_face[u0][k0] != -1) continue;
        int cu = u0, ck = k0;
        int fid = static_cast<int>(faces.size());
        std::vector<int> f;
        while (dir_face[cu][ck] == -1) {
          dir_face[cu][ck] = fid;
          f.push_back(cu);
          int cv = adj[cu][ck];
          int back = find_k(cv, cu);
          ck = (back + 2) % 3;
          cu = cv;
        }
        if (f.size() == 5) ++c5;
        else if (f.size() == 6) ++c6;
        else assert(false);
        faces.push_back(std::move(f));
      }
    }
    assert(c5 == 12 && c6 == n / 2 - 10);
    assert(n - m + static_cast<int>(faces.size()) == 2);

    e55 = 0;
    for (int ei = 0; ei < m; ++ei) {
      auto [u, v] = edges[ei];
      int f1 = dir_face[u][find_k(u, v)];
      int f2 = dir_face[v][find_k(v, u)];
      if (faces[f1].size() == 5 && faces[f2].size() == 5) ++e55;
    }

    for (const auto &f : faces) {
      if (f.size() == 6) {
        U f0 = 0, f1 = 0, vm = 0;
        for (int i = 0; i < 6; ++i) {
          int ei = eid[f[i]][f[(i + 1) % 6]];
          if (i % 2 == 0) f0 |= bit128(ei);
          else f1 |= bit128(ei);
          vm |= bit128(f[i]);
        }
        hex_frames.emplace_back(f0, f1);
        hex_vmasks.push_back(vm);
      }
    }
  }

  // Exact bitmask backtracking enumerating all perfect matchings.
  void enum_pms() {
    pms.clear();
    U full = (n == 128) ? ~U(0) : (bit128(n) - 1);
    auto rec = [&](auto &&self, U rem, U cur) -> void {
      if (!rem) {
        pms.push_back(cur);
        return;
      }
      // Choose uncovered vertex with fewest available neighbors (0/1/2/3).
      int best_u = -1, best_d = 4;
      U x = rem;
      while (x) {
        int u = ctz128(x);
        x &= x - 1;
        int d = 0;
        for (int k = 0; k < 3; ++k)
          if ((rem >> v_nbrs[u][k]) & 1) ++d;
        if (d == 0) return;
        if (d < best_d) {
          best_d = d;
          best_u = u;
          if (d == 1) break;
        }
      }
      U rem_u = rem ^ bit128(best_u);
      for (int k = 0; k < 3; ++k) {
        int v = v_nbrs[best_u][k];
        if ((rem_u >> v) & 1) {
          self(self, rem_u ^ bit128(v), cur | bit128(v_edges[best_u][k]));
        }
      }
    };
    rec(rec, full, 0);
  }

  // Decompose M ^ N into connected cycle edge masks, returning each cycle's mask.
  std::vector<U> cycle_components(U sym_diff) const {
    std::vector<int> adj_e(n, -1);
    std::vector<int> deg(n, 0);
    std::vector<std::array<int, 2>> inc(n);
    std::vector<int> e_list;
    U x = sym_diff;
    while (x) {
      int ei = ctz128(x);
      x &= x - 1;
      int eid_idx = static_cast<int>(e_list.size());
      e_list.push_back(ei);
      auto [u, v] = edges[ei];
      inc[u][deg[u]++] = eid_idx;
      inc[v][deg[v]++] = eid_idx;
    }
    std::vector<uint8_t> vis(e_list.size(), 0);
    std::vector<U> comps;
    for (size_t i = 0; i < e_list.size(); ++i) {
      if (vis[i]) continue;
      U cm = 0;
      int cur = static_cast<int>(i);
      while (!vis[cur]) {
        vis[cur] = 1;
        int ei = e_list[cur];
        cm |= bit128(ei);
        auto [u, v] = edges[ei];
        int nxt = (inc[v][0] == cur) ? inc[v][1] : inc[v][0];
        if (vis[nxt]) nxt = (inc[u][0] == cur) ? inc[u][1] : inc[u][0];
        cur = nxt;
      }
      comps.push_back(cm);
    }
    return comps;
  }

  // Add clause c into minimal antichain (removes supersets).
  static bool add_clause(std::vector<U> &clauses, U c) {
    for (U old : clauses)
      if ((old & c) == old) return false;
    size_t w = 0;
    for (size_t i = 0; i < clauses.size(); ++i) {
      if ((c & clauses[i]) != c) clauses[w++] = clauses[i];
    }
    clauses.resize(w);
    clauses.push_back(c);
    return true;
  }

  // Exact minimum hitting set of `clauses` via scarce-clause branching + greedy disjoint LB.
  static bool find_hit_le(const std::vector<U> &clauses, int budget, U chosen, U forbidden, U &out) {
    // Filter uncovered clauses and check empty clause.
    std::vector<U> unc;
    unc.reserve(clauses.size());
    for (U c : clauses) {
      if (c & chosen) continue;
      U r = c & ~forbidden;
      if (r == 0) return false;
      unc.push_back(r);
    }
    if (unc.empty()) {
      out = chosen;
      return true;
    }
    if (budget == 0) return false;
    // Unit propagation loop.
    while (true) {
      U unit = 0;
      for (U r : unc) {
        if ((r & (r - 1)) == 0) {
          unit = r;
          break;
        }
      }
      if (!unit) break;
      chosen |= unit;
      --budget;
      if (budget < 0) return false;
      size_t w = 0;
      for (size_t i = 0; i < unc.size(); ++i) {
        if (unc[i] & unit) continue;
        U r = unc[i] & ~unit;
        if (!r) return false;
        unc[w++] = r;
      }
      unc.resize(w);
      if (unc.empty()) {
        out = chosen;
        return true;
      }
    }
    if (budget == 0) return false;
    // Greedy disjoint packing lower bound (shortest clauses first).
    std::sort(unc.begin(), unc.end(), [](U a, U b) {
      return popcount128(a) < popcount128(b);
    });
    U used = 0;
    int dis = 0;
    for (U r : unc) {
      if (!(used & r)) {
        used |= r;
        if (++dis > budget) return false;
      }
    }
    U u1 = 0, u2 = 0, u3 = 0;
    int p2 = 0, p3 = 0;
    for (U r : unc) {
      if (!(u2 & r)) {
        u2 |= (u1 & r);
        u1 |= r;
        if (++p2 > 2 * budget) return false;
      }
    }
    u1 = u2 = 0;
    for (U r : unc) {
      if (!(u3 & r)) {
        u3 |= (u2 & r);
        u2 |= (u1 & r);
        u1 |= r;
        if (++p3 > 3 * budget) return false;
      }
    }
    // Branch on shortest uncovered clause.
    U target = unc[0];
    // Order edges in target by descending hit count in unc.
    std::vector<std::pair<int, int>> ord;
    U tx = target;
    while (tx) {
      int e = ctz128(tx);
      tx &= tx - 1;
      U eb = bit128(e);
      int cnt = 0;
      for (U r : unc)
        if (r & eb) ++cnt;
      ord.emplace_back(-cnt, e);
    }
    std::sort(ord.begin(), ord.end());
    U forb_local = forbidden;
    for (const auto &[nc, e] : ord) {
      U eb = bit128(e);
      if (find_hit_le(unc, budget - 1, chosen | eb, forb_local, out)) return true;
      forb_local |= eb;
    }
    return false;
  }

  // Exact f(G, M) (is_anti=false) or af(G, M) (is_anti=true) via lazy cycle separation.
  int exact_forcing_or_anti(size_t mi, bool is_anti, int hint_lb = 1) const {
    U M = pms[mi];
    std::vector<U> clauses;
    // Seed with resonant hexagonal faces incident to M.
    for (const auto &[f0, f1] : hex_frames) {
      if ((M & f0) == f0) add_clause(clauses, is_anti ? f1 : f0);
      else if ((M & f1) == f1) add_clause(clauses, is_anti ? f0 : f1);
    }
    int lb = std::max(is_anti ? 4 : 1, hint_lb);
    while (true) {
      U S = 0;
      while (!find_hit_le(clauses, lb, 0, 0, S)) ++lb;
      bool valid = true;
      int added = 0;
      U covered = S;
      for (size_t ni = 0; ni < pms.size(); ++ni) {
        if (ni == mi) continue;
        U N = pms[ni];
        bool bad = is_anti ? ((N & S) == 0) : ((N & S) == S);
        if (bad) {
          valid = false;
          auto comps = cycle_components(M ^ N);
          // Add the smallest missed cycle clause.
          U best_c = 0;
          int best_sz = MAX_M + 1;
          for (U cm : comps) {
            U cl = is_anti ? (N & cm) : (M & cm);
            if ((cl & S) == 0) {
              int sz = popcount128(cl);
              if (sz < best_sz) {
                best_sz = sz;
                best_c = cl;
              }
            }
          }
          assert(best_c != 0);
          if (!(best_c & covered)) {
            add_clause(clauses, best_c);
            covered |= best_c;
            if (++added >= 16) break;
          } else if (added == 0) {
            add_clause(clauses, best_c);
            ++added;
          }
        }
      }
      if (valid) return popcount128(S);
    }
  }

  // Exact automorphism group of a 3-connected cubic planar graph via rotation propagation.
  std::vector<std::vector<int>> find_aut_edge_perms() const {
    auto find_k = [&](int u, int v) -> int {
      for (int k = 0; k < 3; ++k)
        if (adj[u][k] == v) return k;
      return -1;
    };
    std::vector<std::vector<int>> auts;
    std::vector<int> vmap(n), rmap(n), q(n);
    std::vector<int> eperm(m);
    for (int a0 = 0; a0 < n; ++a0) {
      for (int d0 = 0; d0 < 3; ++d0) {
        for (int orient : {1, -1}) {
          std::fill(vmap.begin(), vmap.end(), -1);
          std::fill(rmap.begin(), rmap.end(), -1);
          vmap[0] = a0;
          rmap[a0] = 0;
          int u1 = adj[0][0];
          int v1 = adj[a0][d0];
          vmap[u1] = v1;
          rmap[v1] = u1;
          int head = 0, tail = 0;
          q[tail++] = 0;
          q[tail++] = u1;
          bool ok = true;
          while (head < tail && ok) {
            int u = q[head++];
            int fu = vmap[u];
            // Find an already-mapped neighbor of u to anchor rotation.
            int anchor_k = -1, anchor_d = -1;
            for (int k = 0; k < 3; ++k) {
              int nu = adj[u][k];
              if (vmap[nu] != -1) {
                int d = find_k(fu, vmap[nu]);
                if (d == -1) {
                  ok = false;
                  break;
                }
                anchor_k = k;
                anchor_d = d;
                break;
              }
            }
            if (!ok || anchor_k == -1) {
              ok = false;
              break;
            }
            for (int j = 0; j < 3; ++j) {
              int nu = adj[u][(anchor_k + j) % 3];
              int nfu = adj[fu][(anchor_d + orient * j + 3) % 3];
              if (vmap[nu] == -1) {
                if (rmap[nfu] != -1) {
                  ok = false;
                  break;
                }
                vmap[nu] = nfu;
                rmap[nfu] = nu;
                q[tail++] = nu;
              } else if (vmap[nu] != nfu) {
                ok = false;
                break;
              }
            }
          }
          if (!ok || tail != n) continue;
          for (int ei = 0; ei < m; ++ei) {
            auto [u, v] = edges[ei];
            int ne = eid[vmap[u]][vmap[v]];
            if (ne < 0) {
              ok = false;
              break;
            }
            eperm[ei] = ne;
          }
          if (ok) auts.push_back(eperm);
        }
      }
    }
    std::sort(auts.begin(), auts.end());
    auts.erase(std::unique(auts.begin(), auts.end()), auts.end());
    return auts;
  }

  static U apply_perm(U mask, const std::vector<int> &perm) {
    U out = 0;
    U x = mask;
    while (x) {
      int e = ctz128(x);
      x &= x - 1;
      out |= bit128(perm[e]);
    }
    return out;
  }

  // Exact Clar and Fries numbers over hexagonal faces.
  void compute_cl_fr(int &Cl, int &Fr) const {
    Cl = 0;
    Fr = 0;
    int nh = static_cast<int>(hex_frames.size());
    std::vector<int> res_idx;
    res_idx.reserve(nh);
    for (U M : pms) {
      res_idx.clear();
      for (int h = 0; h < nh; ++h) {
        if ((M & hex_frames[h].first) == hex_frames[h].first ||
            (M & hex_frames[h].second) == hex_frames[h].second) {
          res_idx.push_back(h);
        }
      }
      int rsz = static_cast<int>(res_idx.size());
      if (rsz > Fr) Fr = rsz;
      if (rsz > Cl) {
        int best = Cl;
        auto bt = [&](auto &&self, int k, U used_v, int cnt) -> void {
          if (cnt > best) best = cnt;
          if (k == rsz || cnt + (rsz - k) <= best) return;
          U vm = hex_vmasks[res_idx[k]];
          if (!(used_v & vm)) self(self, k + 1, used_v | vm, cnt + 1);
          self(self, k + 1, used_v, cnt);
        };
        bt(bt, 0, 0, 0);
        Cl = best;
      }
    }
  }

  // Exact facial frame cover over conformal hexagonal faces.
  int compute_tface() const {
    std::vector<U> clauses;
    for (const auto &[f0, f1] : hex_frames) {
      bool conf0 = false, conf1 = false;
      for (U M : pms) {
        if (!conf0 && (M & f0) == f0) {
          for (U N : pms) {
            if ((M ^ N) == (f0 | f1)) {
              conf0 = conf1 = true;
              break;
            }
          }
        }
        if (conf0 && conf1) break;
      }
      if (conf0) {
        add_clause(clauses, f0);
        add_clause(clauses, f1);
      }
    }
    if (clauses.empty()) return 0;
    int lb = 1;
    U S = 0;
    while (!find_hit_le(clauses, lb, 0, 0, S)) ++lb;
    return popcount128(S);
  }

  // Check if a packing of k pairwise disjoint frames exists from `frames`.
  static bool can_pack(const std::vector<U> &frames, int k, U free_mask) {
    if (k == 0) return true;
    std::vector<U> sub;
    sub.reserve(frames.size());
    for (U f : frames)
      if ((f & free_mask) == f) sub.push_back(f);
    if (static_cast<int>(sub.size()) < k) return false;
    std::sort(sub.begin(), sub.end(), [](U a, U b) {
      return popcount128(a) < popcount128(b);
    });
    int need = 0;
    for (int i = 0; i < k - 1; ++i) need += popcount128(sub[i]);
    int max_allowed = popcount128(free_mask) - need;
    while (!sub.empty() && popcount128(sub.back()) > max_allowed) sub.pop_back();
    if (static_cast<int>(sub.size()) < k) return false;
    need += popcount128(sub[k - 1]);
    if (need > popcount128(free_mask)) return false;
    // Greedy check.
    U used = 0;
    int got = 0;
    for (U r : sub) {
      if (!(used & r)) {
        used |= r;
        if (++got == k) return true;
      }
    }
    // Scarce-edge branching.
    int cnt[MAX_M] = {};
    for (U r : sub) {
      U x = r;
      while (x) {
        int e = ctz128(x);
        x &= x - 1;
        ++cnt[e];
      }
    }
    int best_e = -1, best_c = 1e9;
    U fx = free_mask;
    while (fx) {
      int e = ctz128(fx);
      fx &= fx - 1;
      if (cnt[e] > 0 && cnt[e] < best_c) {
        best_c = cnt[e];
        best_e = e;
      }
    }
    if (best_e == -1) return false;
    U eb = bit128(best_e);
    for (U r : sub) {
      if (r & eb) {
        if (can_pack(sub, k - 1, free_mask ^ r)) return true;
      }
    }
    return can_pack(sub, k, free_mask ^ eb);
  }

  // Extract all inclusion-minimal frames (ordered halves of connected conformal cycles)
  // and solve exact cf, nu_fr (feasible when pms.size() <= 1000).
  void compute_cf_and_nu(int tface, int &nu_fr, int &cf, int &min_frame_cnt) const {
    std::vector<U> all_f;
    // Fast exact single-cycle detector over stack arrays (finds 100% of connected conformal frames).
    auto is_single_cycle = [&](U sd) -> bool {
      if (!sd) return false;
      int total = popcount128(sd);
      int deg[MAX_N] = {};
      int inc0[MAX_N];
      int inc1[MAX_N];
      std::fill(inc0, inc0 + n, -1);
      std::fill(inc1, inc1 + n, -1);
      U x = sd;
      while (x) {
        int ei = ctz128(x);
        x &= x - 1;
        auto [u, v] = edges[ei];
        if (deg[u] == 0) inc0[u] = ei;
        else if (deg[u] == 1) inc1[u] = ei;
        else return false;
        ++deg[u];
        if (deg[v] == 0) inc0[v] = ei;
        else if (deg[v] == 1) inc1[v] = ei;
        else return false;
        ++deg[v];
      }
      int e0 = ctz128(sd);
      int start_u = edges[e0].first;
      int cur_e = e0;
      int cur_v = edges[e0].second;
      int steps = 1;
      while (cur_v != start_u && steps <= total) {
        int nxt = (inc0[cur_v] == cur_e) ? inc1[cur_v] : inc0[cur_v];
        if (nxt == -1) return false;
        cur_v = (edges[nxt].first == cur_v) ? edges[nxt].second : edges[nxt].first;
        cur_e = nxt;
        ++steps;
      }
      return steps == total && cur_v == start_u;
    };

    for (size_t i = 0; i < pms.size(); ++i) {
      U M = pms[i];
      for (size_t j = i + 1; j < pms.size(); ++j) {
        U N = pms[j];
        U sd = M ^ N;
        if (is_single_cycle(sd)) {
          all_f.push_back(M & ~N);
          all_f.push_back(N & ~M);
        }
      }
    }
    // Deduplicate and prune supersets to obtain exact minimal frame family.
    std::sort(all_f.begin(), all_f.end(), [](U a, U b) {
      int pa = popcount128(a), pb = popcount128(b);
      if (pa != pb) return pa < pb;
      return a < b;
    });
    all_f.erase(std::unique(all_f.begin(), all_f.end()), all_f.end());
    std::vector<U> clauses;
    for (U x : all_f) add_clause(clauses, x);

    int lb = std::max(tface, 1);
    U S = 0;
    while (true) {
      while (!find_hit_le(clauses, lb, 0, 0, S)) ++lb;
      // Lazy separation safety check: verify M & S <= N has no counterexample.
      bool ok = true;
      for (size_t i = 0; i < pms.size() && ok; ++i) {
        U ms = pms[i] & S;
        for (size_t j = 0; j < pms.size(); ++j) {
          if (i == j) continue;
          if ((ms & ~pms[j]) == 0) {
            ok = false;
            auto comps = cycle_components(pms[i] ^ pms[j]);
            for (U cm : comps) {
              U fr = pms[i] & cm;
              if ((fr & S) == 0) add_clause(clauses, fr);
            }
            break;
          }
        }
      }
      if (ok) break;
    }
    cf = popcount128(S);
    min_frame_cnt = static_cast<int>(clauses.size());

    // Exact nu_fr across ALL minimal frames (never assume nu_fr >= tface!).
    U full_m = (m == 128) ? ~U(0) : (bit128(m) - 1);
    std::vector<U> short_f;
    for (U f : clauses)
      if (popcount128(f) <= 6) short_f.push_back(f);
    nu_fr = 0;
    for (int k = cf; k >= 1; --k) {
      if (can_pack(short_f, k, full_m) || can_pack(clauses, k, full_m)) {
        nu_fr = k;
        break;
      }
    }
  }

  CageResult run(const RawGraph &pg, int id, bool do_full, bool parallel_pms, bool use_orbits) {
    init(pg);
    enum_pms();
    CageResult res;
    res.id = id;
    res.n = n;
    res.e55 = e55;
    res.pm_count = static_cast<uint64_t>(pms.size());
    compute_cl_fr(res.cl, res.fr);

    int np = static_cast<int>(pms.size());
    std::vector<std::pair<int, uint64_t>> reps;
    if (use_orbits) {
      auto auts = find_aut_edge_perms();
      std::map<U, std::pair<int, uint64_t>> orb;
      for (int i = 0; i < np; ++i) {
        U canon = pms[i];
        for (const auto &perm : auts) {
          U pm2 = apply_perm(pms[i], perm);
          if (pm2 < canon) canon = pm2;
        }
        auto it = orb.find(canon);
        if (it == orb.end()) orb.emplace(canon, std::make_pair(i, uint64_t(1)));
        else ++it->second.second;
      }
      reps.reserve(orb.size());
      for (const auto &[c, p] : orb) reps.push_back(p);
    } else {
      reps.reserve(np);
      for (int i = 0; i < np; ++i) reps.emplace_back(i, uint64_t(1));
    }

    int nr = static_cast<int>(reps.size());
    std::vector<int> fvals(nr, 0), afvals(nr, 0);
    if (parallel_pms) {
#pragma omp parallel for schedule(dynamic, 1)
      for (int r = 0; r < nr; ++r) {
        fvals[r] = exact_forcing_or_anti(reps[r].first, false, 1);
        afvals[r] = exact_forcing_or_anti(reps[r].first, true, 4);
      }
    } else {
      for (int r = 0; r < nr; ++r) {
        fvals[r] = exact_forcing_or_anti(reps[r].first, false, 1);
        afvals[r] = exact_forcing_or_anti(reps[r].first, true, 4);
      }
    }
    std::map<int, uint64_t> fhist, afhist;
    for (int r = 0; r < nr; ++r) {
      fhist[fvals[r]] += reps[r].second;
      afhist[afvals[r]] += reps[r].second;
    }
    res.f_min = fhist.begin()->first;
    res.f_max = fhist.rbegin()->first;
    res.af_min = afhist.begin()->first;
    res.af_max = afhist.rbegin()->first;
    res.f_hist = format_spec(fhist, res.f_cont, res.f_gaps);
    res.af_hist = format_spec(afhist, res.af_cont, res.af_gaps);

    if (do_full) {
      res.tface = compute_tface();
      compute_cf_and_nu(res.tface, res.nu_fr, res.cf, res.min_frames);
    }
    return res;
  }
};

}  // namespace

int main(int argc, char **argv) {
  bool primal_in = false;
  bool do_full = false;
  bool parallel_pms = false;
  bool emit_gaps = false;
  bool use_orbits = false;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--primal") primal_in = true;
    else if (a == "--full") do_full = true;
    else if (a == "--parallel-pms") parallel_pms = true;
    else if (a == "--gaps-only") emit_gaps = true;
    else if (a == "--orbits") use_orbits = true;
    else {
      std::cerr << "usage: fullerene_forcing [--primal] [--full] [--parallel-pms] [--orbits] [--gaps-only] < stream\n";
      return 2;
    }
  }
  if (!read_planar_code_header(stdin)) return 0;
  std::vector<RawGraph> graphs;
  RawGraph g;
  while (read_next_planar_code(stdin, g)) {
    graphs.push_back(primal_in ? g : dual_to_primal(g));
  }
  int ng = static_cast<int>(graphs.size());
  std::vector<CageResult> results(ng);
  if (parallel_pms || ng == 1) {
    for (int i = 0; i < ng; ++i) {
      CageSolver s;
      results[i] = s.run(graphs[i], i + 1, do_full, parallel_pms, use_orbits);
    }
  } else {
#pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < ng; ++i) {
      CageSolver s;
      results[i] = s.run(graphs[i], i + 1, do_full, false, use_orbits);
    }
  }

  std::cout << "id,n,e55,pm,Cl,Fr,tface,nu_fr,cf,f_min,f_max,f_cont,f_gaps,af_min,af_max,af_cont,af_gaps,min_frames,f_hist,af_hist\n";
  for (const auto &r : results) {
    if (emit_gaps && r.f_cont && r.af_cont) continue;
    std::cout << r.id << ',' << r.n << ',' << r.e55 << ',' << r.pm_count << ','
              << r.cl << ',' << r.fr << ',' << r.tface << ',' << r.nu_fr << ',' << r.cf << ','
              << r.f_min << ',' << r.f_max << ',' << (r.f_cont ? 1 : 0) << ',' << r.f_gaps << ','
              << r.af_min << ',' << r.af_max << ',' << (r.af_cont ? 1 : 0) << ',' << r.af_gaps << ','
              << r.min_frames << ',' << r.f_hist << ',' << r.af_hist << '\n';
  }
  return 0;
}
