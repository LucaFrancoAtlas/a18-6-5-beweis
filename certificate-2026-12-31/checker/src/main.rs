//! Independent checker for the exclusion of a 70-word binary code (n=18, d=6, w=5).
//! It trusts nothing in the input: every case list and every candidate list is rebuilt here.
//! Standard library only. See PROOF.md for the argument that these finite checks complete.
use std::{collections::{BTreeSet, HashSet}, env, fs, process::exit, sync::atomic::{AtomicUsize, Ordering}, sync::Mutex, thread};

type Fam = Vec<u32>; // sorted 4-subsets of {0..15} as bit masks
const NEED: usize = 35; // 70 words minus the 35 fixed ones
const GROUP: u64 = 933_120; // |S3 wr S5|

fn fail(msg: String) -> ! { eprintln!("REJECTED: {msg}"); exit(1) }
macro_rules! need { ($c:expr, $($a:tt)*) => { if !$c { fail(format!($($a)*)) } } }
fn meet(a: u32, b: u32) -> u32 { (a & b).count_ones() }
fn triple(i: u32) -> u32 { 7 << (3 * i) }
fn transversal(b: u32) -> bool { (0..5).all(|i| meet(b, triple(i)) <= 1) }

// ---------- all sets of `left` pairwise compatible blocks ----------
type Bits = [u64; 11];
struct Search<'a> { adj: &'a [Bits], blk: &'a [u32], out: Vec<Fam>, cur: Vec<u32> }
fn count(b: &Bits) -> u32 { b.iter().map(|x| x.count_ones()).sum() }
impl<'a> Search<'a> {
    // Greedy partition of `mask` into classes of pairwise INCOMPATIBLE blocks. A compatible set has
    // at most one block per class, so fewer than `left` classes means no completion. Removing the
    // last class entirely leaves a set partitioned into one class fewer.
    fn walk(&mut self, mut mask: Bits, left: usize) {
        if left == 0 { let mut f = self.cur.clone(); f.sort_unstable(); self.out.push(f); return }
        if (count(&mask) as usize) < left { return }
        let mut classes: Vec<Vec<usize>> = vec![];
        let mut rest = mask;
        while count(&rest) > 0 {
            let mut open = rest;
            let mut class = vec![];
            for w in 0..11 { while open[w] != 0 {
                let v = 64 * w + open[w].trailing_zeros() as usize;
                class.push(v);
                rest[v / 64] &= !(1 << (v % 64));
                open[v / 64] &= !(1 << (v % 64));
                for k in 0..11 { open[k] &= !self.adj[v][k] }
            } }
            classes.push(class);
        }
        while classes.len() >= left {
            for v in classes.pop().unwrap() {
                mask[v / 64] &= !(1 << (v % 64));
                let mut next = mask;
                for k in 0..11 { next[k] &= self.adj[v][k] }
                self.cur.push(self.blk[v]);
                self.walk(next, left - 1);
                self.cur.pop();
            }
        }
    }
}
fn families(blk: &[u32], left: usize) -> Vec<Fam> {
    let mut adj = vec![[0u64; 11]; blk.len()];
    let mut all = [0u64; 11];
    for i in 0..blk.len() {
        all[i / 64] |= 1 << (i % 64);
        for j in 0..blk.len() { if i != j && meet(blk[i], blk[j]) <= 1 { adj[i][j / 64] |= 1 << (j % 64) } }
    }
    let mut s = Search { adj: &adj, blk, out: vec![], cur: vec![] };
    s.walk(all, left);
    s.out
}

// ---------- step 1: the class list is complete ----------
fn group() -> Vec<[u8; 16]> {
    let s3 = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let mut out = vec![];
    for code in 0..3125usize {
        let p: Vec<usize> = (0..5).map(|i| code / 5usize.pow(i) % 5).collect();
        if p.iter().collect::<HashSet<_>>().len() < 5 { continue }
        for c in 0..7776usize {
            let mut g = [15u8; 16];
            for i in 0..5 { for k in 0..3 { g[3 * i + k] = (3 * p[i] + s3[c / 6usize.pow(i as u32) % 6][k]) as u8 } }
            out.push(g);
        }
    }
    out
}
fn image(g: &[u8; 16], f: &[u32]) -> Fam {
    let mut v: Fam = f.iter().map(|&b| (0..16).filter(|i| b >> i & 1 == 1).map(|i| 1u32 << g[i as usize]).sum()).collect();
    v.sort_unstable();
    v
}
fn classification(classes: &[Fam], blocks: &[u32]) {
    let g = group();
    need!(g.len() as u64 == GROUP, "group order {}", g.len());
    // Left side: labelled families represented by the list, each counted once per point of degree 4 among 0..14.
    let (mut left, mut labelled) = (0u64, 0u64);
    let mut canon = BTreeSet::new();
    for f in classes {
        need!(f.len() == 15 && f.windows(2).all(|w| w[0] < w[1]) && f.iter().all(|b| blocks.contains(b)), "malformed class");
        for i in 0..15 { for j in 0..i { need!(meet(f[i], f[j]) <= 1, "class is not a packing") } }
        let (mut stab, mut least) = (0u64, f.clone());
        for p in &g { let h = image(p, f); if &h == f { stab += 1 } if h < least { least = h } }
        need!(canon.insert(least), "two listed classes are equivalent");
        need!(GROUP % stab == 0, "stabiliser");
        labelled += GROUP / stab;
        left += GROUP / stab * (0..15).filter(|p| f.iter().filter(|&&b| b >> p & 1 == 1).count() == 4).count() as u64;
        // No 21st block fits at a point: every point of a code lies in at most 20 words.
        for b in 0u32..1 << 17 { if b.count_ones() == 4 {
            let clash = f.iter().any(|&x| meet(b, x) > 1) || (0..5).any(|i| meet(b, triple(i) | 1 << 16) > 1);
            need!(clash, "a class extends to degree 21");
        } }
    }
    // Right side: 15 choices of the point, times all families whose point 0 has degree 4.
    let zero: Vec<u32> = blocks.iter().cloned().filter(|b| b & 1 == 1).collect();
    let mut stars = BTreeSet::new();
    for s in families(&zero, 4) { stars.insert(s); }
    let g0: Vec<_> = g.iter().filter(|p| p[0] == 0).collect();
    let mut right = 0u64;
    let total = stars.len();
    let mut orbits = vec![];
    while let Some(s) = stars.iter().next().cloned() {
        let orbit: BTreeSet<Fam> = g0.iter().map(|p| image(p, &s)).collect();
        for t in &orbit { need!(stars.remove(t), "star orbit") }
        let rest: Vec<u32> = blocks.iter().cloned().filter(|b| b & 1 == 0 && s.iter().all(|&x| meet(x, *b) <= 1)).collect();
        let n = families(&rest, 11).len() as u64;
        orbits.push((orbit.len(), n));
        right += 15 * orbit.len() as u64 * n;
    }
    need!(left == right, "class list incomplete: {left} against {right}");
    println!("step 1  {} inequivalent classes, {labelled} labelled families, none extends to degree 21", classes.len());
    println!("        double count {left} = {right} ({total} stars, orbits x completions {orbits:?})");
}

// ---------- step 2: every pair of links is closed by a group certificate ----------
struct Reader<'a> { d: &'a [u8], at: usize }
impl<'a> Reader<'a> {
    fn byte(&mut self) -> usize { need!(self.at < self.d.len(), "certificate ends early"); self.at += 1; self.d[self.at - 1] as usize }
    fn num(&mut self, n: usize) -> usize { (0..n).fold(0, |a, i| a | self.byte() << (8 * i)) }
}
#[derive(Default, Clone)]
struct Stat { cases: u64, weighted: u64, words: u64, most: usize, groups: usize }
fn pairs(id: usize, f: &Fam, blocks: &[u32], data: &[u8], export: Option<&String>) -> Stat {
    let second: Vec<u32> = blocks.iter().cloned().filter(|&b| f.iter().all(|&x| meet(x, b) <= 2)).collect();
    let mut links = families(&second, 15);
    links.sort_unstable();
    need!(links.windows(2).all(|w| w[0] < w[1]), "class {id}: duplicate link");
    if let Some(dir) = export {
        let raw: Vec<u8> = links.iter().flatten().flat_map(|&b| (b as u16).to_le_bytes()).collect();
        fs::write(format!("{dir}/{id:02}.links"), raw).unwrap_or_else(|e| fail(e.to_string()));
    }
    // Words that avoid both centres and meet the 20 words through the first centre in at most two points.
    let first: Vec<u32> = (0u32..1 << 16).filter(|&w| w.count_ones() == 5 && (0..5).all(|i| meet(w, triple(i)) <= 2) && f.iter().all(|&x| meet(w, x) <= 2)).collect();
    let mut r = Reader { d: data, at: 0 };
    let mut st = Stat::default();
    for (n, h) in links.iter().enumerate() {
        let pool: Vec<u32> = first.iter().cloned().filter(|&w| h.iter().all(|&x| meet(w, x) <= 2)).collect();
        st.cases += 1; st.words += pool.len() as u64; st.most = st.most.max(pool.len());
        if pool.is_empty() { continue }
        need!(r.at < data.len(), "class {id}: certificate missing for link {n}");
        if data[r.at] != 255 {
            // One byte per candidate: its group. Two candidates in one group must share at least 3 points.
            let mut groups: Vec<Vec<u32>> = vec![vec![]; NEED - 1];
            for &w in &pool {
                let c = r.byte();
                need!(c < NEED - 1, "class {id} link {n}: too many groups");
                need!(groups[c].iter().all(|&v| meet(v, w) >= 3), "class {id} link {n}: false conflict");
                groups[c].push(w);
            }
            st.groups = st.groups.max(groups.iter().filter(|g| !g.is_empty()).count());
        } else {
            // Weighted groups: total weight < 35 * (least total weight paid by a candidate).
            r.byte(); st.weighted += 1;
            let m = r.num(2);
            let (mut cost, mut paid) = (0u64, vec![0u64; pool.len()]);
            for _ in 0..m {
                let (weight, size) = (r.num(4) as u64, r.num(1));
                need!(weight > 0 && size > 0, "class {id} link {n}: bad group");
                let mut members: Vec<usize> = vec![];
                for _ in 0..size {
                    let i = r.num(2);
                    need!(i < pool.len() && members.iter().all(|&j| meet(pool[j], pool[i]) >= 3 && i != j), "class {id} link {n}: false conflict");
                    members.push(i); paid[i] += weight;
                }
                cost += weight;
            }
            let unit = *paid.iter().min().unwrap_or(&0);
            need!(cost < NEED as u64 * unit, "class {id} link {n}: bound {cost} not below 35 * {unit}");
        }
    }
    need!(r.at == data.len(), "class {id}: unused certificate bytes");
    st
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let known = ["--jobs", "--only", "--export-links"];
    let bad = a.len() < 3 || a.len() % 2 == 0 || a[3..].chunks(2).any(|c| !known.contains(&c[0].as_str()))
        || known.iter().any(|k| a.iter().filter(|x| x == k).count() > 1);
    if bad { fail("usage: check70 classes.txt CERT_DIR [--jobs N] [--only CLASS] [--export-links DIR]".into()) }
    let opt = |k: &str| a.iter().position(|x| x == k).map(|i| a[i + 1].parse::<usize>().unwrap_or_else(|_| fail(format!("{k} needs a number"))));
    let blocks: Vec<u32> = (0u32..1 << 16).filter(|&b| b.count_ones() == 4 && transversal(b)).collect();
    need!(blocks.len() == 675, "block count");
    let text = fs::read_to_string(&a[1]).unwrap_or_else(|e| fail(e.to_string()));
    let classes: Vec<Fam> = text.lines().map(|l| l.split_whitespace().map(|x| x.parse().unwrap_or_else(|_| fail("bad number".into()))).collect()).collect();
    classification(&classes, &blocks);
    let ids: Vec<usize> = match opt("--only") { Some(i) => vec![i], None => (0..classes.len()).collect() };
    need!(ids.iter().all(|&i| i < classes.len()), "no such class");
    let (next, sum) = (AtomicUsize::new(0), Mutex::new(vec![]));
    thread::scope(|s| for _ in 0..opt("--jobs").unwrap_or(1) { s.spawn(|| loop {
        let k = next.fetch_add(1, Ordering::SeqCst);
        if k >= ids.len() { return }
        let id = ids[k];
        let data = fs::read(format!("{}/{id:02}.bin", a[2])).unwrap_or_else(|e| fail(format!("class {id}: {e}")));
        let st = pairs(id, &classes[id], &blocks, &data, a.iter().position(|x| x == "--export-links").map(|i| &a[i + 1]));
        println!("class {id:2}  links {:6}  weighted {:4}  largest pool {}", st.cases, st.weighted, st.most);
        sum.lock().unwrap().push(st);
    }); });
    let v = sum.into_inner().unwrap();
    need!(v.len() == ids.len(), "worker lost");
    let (c, w, t) = v.iter().fold((0, 0, 0), |z, s| (z.0 + s.cases, z.1 + s.weighted, z.2 + s.words));
    println!("step 2  {c} cases closed, {} by at most {} plain groups, {w} by weighted groups, {t} candidate words checked", c - w, v.iter().map(|s| s.groups).max().unwrap());
    if ids.len() == classes.len() { println!("PASS  no 70 words exist: A(18,6,5) <= 69, given PROOF.md") } else { println!("PARTIAL  only the selected class was checked"); exit(2) }
}
