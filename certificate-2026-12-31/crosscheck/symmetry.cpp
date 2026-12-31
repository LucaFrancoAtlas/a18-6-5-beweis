// Symmetry cross-check for the two full points in PROOF.md.
// Run from the package root after ./verify.sh. See crosscheck/README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Mask = uint16_t;
using Bits = __uint128_t;          // one bit for each of the 82 families
using Family = array<Mask, 15>;
using Perm = array<uint8_t, 16>;
constexpr int n = 82;

Family fs[n];
vector<Perm> auts[n];
vector<Perm> good[n][n];           // p for which (F_i, p F_j) is compatible
Bits admit[65536], member[65536];  // compatible families, containing families

void check(bool ok, const string& msg) {
    if (!ok) throw runtime_error(msg);
}

bool is_block(unsigned k) {
    if (k >= 65536 || __builtin_popcount(k) != 4) return false;
    for (int j = 0; j < 5; ++j)
        if (__builtin_popcount((k >> (3*j)) & 7) > 1) return false;
    return true;
}

void read_classes() {
    ifstream in("classes.txt");
    check(bool(in), "cannot open classes.txt");
    string line;
    for (int i = 0; i < n; ++i) {
        check(bool(getline(in, line)), "missing class");
        istringstream row(line);
        for (int j = 0; j < 15; ++j) {
            unsigned k;
            check(bool(row >> k) && is_block(k), "invalid block");
            if (j) check(fs[i][j-1] < k, "blocks must be strictly increasing");
            for (int l = 0; l < j; ++l)
                check(__builtin_popcount(fs[i][l] & k) <= 1, "invalid family");
            fs[i][j] = Mask(k);
            member[k] |= Bits(1) << i;
        }
        row >> ws;
        check(row.eof(), "extra data in class");
    }
    check(!getline(in, line) && in.eof() && !in.bad(), "unexpected class data");
}

Mask move_block(Mask k, const Perm& p) {
    Mask b = 0;
    for (unsigned t = k; t; t &= t-1) b |= 1u << p[__builtin_ctz(t)];
    return b;
}

Family image(Family h, const Perm& p) {
    for (Mask& b : h) b = move_block(b, p);
    sort(h.begin(), h.end());
    return h;
}

Perm inverse(const Perm& p) {
    Perm t;
    for (int a = 0; a < 16; ++a) t[p[a]] = a;
    return t;
}

Family canon(int i, const Family& h) {
    Family best = h;
    for (const auto& a : auts[i]) best = min(best, image(h, a));
    return best;
}

void enumerate() {
    vector<Mask> blocks;
    for (unsigned k = 0; k < 65536; ++k) if (is_block(k)) {
        blocks.push_back(Mask(k));
        for (int i = 0; i < n; ++i) {
            bool ok = true;
            for (Mask a : fs[i]) if (__builtin_popcount(a & k) > 2) ok = false;
            if (ok) admit[k] |= Bits(1) << i;
        }
    }
    check(blocks.size() == 675, "block count");

    // Permute the triples and each triple's three points. Point 15 is fixed.
    array<int, 5> g = {0, 1, 2, 3, 4};
    array<int, 3> a = {0, 1, 2};
    vector<array<int, 3>> s;
    do { s.push_back(a); } while (next_permutation(a.begin(), a.end()));

    Mask moved[65536] = {};
    int ng = 0;
    do {
        for (int code = 0; code < 7776; ++code) {
            Perm p;
            p[15] = 15;
            int r = code;
            for (int i = 0; i < 5; ++i, r /= 6)
                for (int l = 0; l < 3; ++l)
                    p[3*i+l] = 3*g[i] + s[r%6][l];
            ++ng;
            for (Mask k : blocks) {
                moved[k] = move_block(k, p);
                if (__builtin_popcount(moved[k]) != 4) throw runtime_error("invalid map");
            }

            // Test every first family at once. If p F_j equals F_j, save p
            // as a stabiliser element even if no compatible first family exists.
            for (int j = 0; j < n; ++j) {
                Bits avail = (Bits(1) << n) - 1, same = Bits(1) << j;
                for (Mask x : fs[j]) {
                    Mask im = moved[x];
                    avail &= admit[im];
                    same &= member[im];
                    if (!(avail | same)) break;
                }
                if (same) auts[j].push_back(p);
                while (avail) {
                    auto lo = uint64_t(avail);
                    int i = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(uint64_t(avail >> 64));
                    good[i][j].push_back(p);
                    avail &= avail-1;
                }
            }
        }
    } while (next_permutation(g.begin(), g.end()));
    check(ng == 933120, "group order");
}

// Rust exports each sorted family as 15 little-endian 16-bit masks.
void compare_links(int i, vector<Family>& links) {
    sort(links.begin(), links.end());
    string path = "work/links/" + to_string(100+i).substr(1) + ".links";
    check(adjacent_find(links.begin(), links.end()) == links.end(), "duplicate in " + path);
    ifstream f(path, ios::binary);
    check(bool(f), "cannot open " + path + " (run ./verify.sh first)");
    for (size_t j = 0; j < links.size(); ++j) {
        unsigned char buf[30];
        if (!f.read(reinterpret_cast<char*>(buf), sizeof buf))
            throw runtime_error("short read in " + path);
        for (int l = 0; l < 15; ++l) {
            unsigned v = buf[2*l] | (unsigned(buf[2*l+1]) << 8);
            if (v != links[j][l])
                throw runtime_error("mismatch in " + path + " at link " + to_string(j));
        }
    }
    check(f.peek() == char_traits<char>::eof() && f.eof() && !f.bad(), "extra data or read error in " + path);
}

int main() try {
    read_classes();
    enumerate();
    uint64_t ordered = 0, upper = 0, diag = 0, all_links = 0;
    uint64_t ordered_reps = 0, unordered_reps = 0, fixed = 0;
    for (int i = 0; i < n; ++i) {
        check(!auts[i].empty(), "missing identity");
        vector<Family> links;
        for (int j = 0; j < n; ++j) {
            const auto& maps = good[i][j];
            check(maps.size() == good[j][i].size(), "inconsistent reverse map count");
            ordered += maps.size();
            if (i <= j) upper += maps.size();
            if (i == j) diag += maps.size();

            // Deduplicate equal images p F_j. Keep one map for the inverse below.
            map<Family, Perm> reps;
            for (const auto& p : maps) reps.try_emplace(image(fs[j], p), p);
            check(reps.size() * auts[j].size() == maps.size(), "orbit size mismatch");
            set<Family> x, y, swap_fixed;
            for (const auto& [h, p] : reps) {
                links.push_back(h);
                Family b = canon(i, h);
                x.insert(b);
                // Swapping sends (i,j,p) to (j,i,p^-1). For unequal types
                // keep i < j. Equal types require a comparison within (i,i).
                if (i == j) {
                    Family other = canon(i, image(fs[i], inverse(p)));
                    if (b == other) swap_fixed.insert(b);
                    b = min(b, other);
                }
                if (i <= j) y.insert(b);
            }
            ordered_reps += x.size();
            unordered_reps += y.size();
            fixed += swap_fixed.size();
        }
        compare_links(i, links);
        all_links += links.size();
    }
    check(2*upper == ordered + diag, "map count fails the swap check");
    check(2*unordered_reps == ordered_reps + fixed, "orbit count fails the swap check");
    cout << "valid ordered maps: " << ordered << " including " << diag << " on the diagonal\n"
         << "normalized F, labelled G: " << all_links << "\n"
         << "maps with i<=j: " << upper << "\n"
         << "reps before centre swap: " << ordered_reps << "\n"
         << "reps allowing swap: " << unordered_reps << "\n"
         << "ordered representatives fixed by swap: " << fixed << "\n"
         << "Rust link lists matched: " << n << "\n";
} catch (const exception& e) {
    cerr << "REJECTED: " << e.what() << '\n';
    return 1;
}
