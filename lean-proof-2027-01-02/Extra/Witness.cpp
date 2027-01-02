// Untrusted witness producer, adapted from LLAtlas-A18-6-5-Exact/generate/classify.cpp.
// Each line: number of blocks, zero-based target index, sorted input masks,
// then 16 input coordinates in target order. Images of representatives
// under g are inputs to Lean's strip operation with coordinate order g.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using u = unsigned;
using B = bitset<675>;
using P = array<unsigned char, 16>;
using Star = array<u,4>;
using Fam = array<u,15>;
vector<u> blk;
B thru[16], comp[675];

u image(const P &g, u mask) {
  u r = 0;
  for (; mask; mask &= mask - 1) r |= 1u << g[__builtin_ctz(mask)];
  return r;
}

template <size_t n>
array<u,n> transport(const P &g, const array<u,n> &r) {
  array<u,n> t;
  for (size_t i = 0; i < n; ++i) t[i] = image(g, r[i]);
  sort(t.begin(), t.end());
  return t;
}

template <typename Key>
void writeRows(const map<Key, pair<size_t,P>> &rows) {
  for (const auto &[input, witness] : rows) {
    cout << input.size() << " " << witness.first;
    for (auto v : input) cout << " " << v;
    for (auto v : witness.second) cout << " " << unsigned(v);
    cout << "\n";
  }
}

struct Search {
  set<Fam> &pool;
  vector<u> cur;
  void visit(B avail, u done, int p, int lo, int budget) {
    if (p < 0) {
      if (cur.size() == 15) {
        Fam f;
        copy(cur.begin(), cur.end(), f.begin());
        sort(f.begin(), f.end());
        if (!pool.insert(f).second) throw logic_error("repeated family");
        return;
      }
      int best = 676;
      for (int q = 0; q < 16; ++q) if (!(done >> q & 1)) {
        int c = (avail & thru[q]).count();
        if (c < best) { best = c; p = q; }
      }
      if (p < 0) return;
      lo = 0;
    }
    int deg = 0;
    for (u b : cur) deg += (b >> p) & 1;
    int cap = (p == 15 ? 5 : 4);
    B a = avail & thru[p];
    if (deg < cap) {
      // GNU libstdc++ bitset extensions, as in the original generator.
      for (size_t i = a._Find_first(); i < 675; i = a._Find_next(i)) {
        if (int(i) < lo) continue;
        cur.push_back(blk[i]);
        visit(avail & comp[i], done, p, int(i)+1, budget);
        cur.pop_back();
      }
    }
    int left = budget - (cap - deg);
    if (left >= 0) visit(avail & ~thru[p], done | (1u << p), -1, 0, left);
  }
};

int main() {
  // A non-involutive test detects confusion between image and pullback.
  P tiny{1,2,0,3,4,5,6,7,8,9,10,11,12,13,14,15};
  assert(image(tiny, 1) == 2 && image(tiny, 4) == 1 && image(tiny, 7) == 7);
  for (u m=0; m<65536; ++m) {
    if (__builtin_popcount(m) != 4) continue;
    bool ok = true;
    for (int g=0; g<5; ++g) ok &= __builtin_popcount((m >> (3*g)) & 7) <= 1;
    if (ok) blk.push_back(m);
  }
  assert(blk.size() == 675);
  for (int i=0; i<675; ++i) {
    for (int q=0; q<16; ++q) if ((blk[i] >> q) & 1) thru[q][i] = true;
    for (int j=0; j<675; ++j) comp[i][j] = __builtin_popcount(blk[i] & blk[j]) <= 1;
  }
  vector<P> group;
  int s3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  int s5[5] = {0,1,2,3,4};
  do {
    for (int c=0; c<7776; ++c) {
      P g{};
      int x = c;
      for (int i=0; i<5; ++i) {
        int s = x % 6;
        x /= 6;
        for (int k=0; k<3; ++k) g[3*i+k] = 3*s5[i] + s3[s][k];
      }
      g[15] = 15;
      group.push_back(g);
    }
  } while (next_permutation(s5,s5+5));

  set<Star> stars;
  vector<int> atZero;
  for (int i=0; i<675; ++i) if (blk[i] & 1) atZero.push_back(i);
  for (int a : atZero)
    for (int b : atZero) if (b>a && comp[a][b])
      for (int c : atZero) if (c>b && comp[a][c] && comp[b][c])
        for (int d : atZero) if (d>c && comp[a][d] && comp[b][d] && comp[c][d])
          stars.insert({blk[a],blk[b],blk[c],blk[d]});
  vector<Star> reps;
  map<Star, pair<size_t,P>> starRows;
  while (!stars.empty()) {
    Star r = *stars.begin();
    for (auto &g : group) if (g[0]==0) {
      Star t = transport(g,r);
      if (stars.erase(t)) starRows[t] = {reps.size(),g};
    }
    reps.push_back(r);
  }
  assert(reps.size() == 3 && starRows.size() == 24624);
  writeRows(starRows);

  set<Fam> pool;
  for (auto &r : reps) {
    Search e{pool,{}};
    B av; av.set();
    for (u b : r) {
      e.cur.push_back(b);
      int i = lower_bound(blk.begin(),blk.end(),b)-blk.begin();
      av &= comp[i];
    }
    size_t before = pool.size();
    e.visit(av & ~thru[0],1,-1,0,5);
    cerr << "star";
    for (u b : r) cerr << " " << b;
    cerr << " -> " << pool.size()-before << " completions\n";
  }
  set<Star> repSet(reps.begin(),reps.end());
  map<Fam, pair<size_t,P>> famRows;
  size_t count = 0;
  while (!pool.empty()) {
    Fam f = *pool.begin();
    for (auto &g : group) {
      int p = 0;
      while (g[p]!=0) ++p;
      Star t;
      int n = 0;
      for (u b : f) if ((b >> p) & 1) {
        if (n<4) t[n] = image(g,b);
        ++n;
      }
      if (n != 4) continue;
      sort(t.begin(),t.end());
      if (!repSet.count(t)) continue;
      Fam h = transport(g,f);
      if (pool.erase(h)) famRows[h] = {count,g};
    }
    ++count;
  }
  assert(count == 82 && famRows.size() == 8832);
  writeRows(famRows);
  cerr << starRows.size() << " star witnesses, " << famRows.size()
       << " family witnesses, " << count << " classes\n";
}
