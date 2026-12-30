"""Reconstruct ordered coverage from incidences alone, using the Python standard library.

Run from this directory with a path to the unpacked verification data directory.
Only links.txt, roots and masks are read. The output is a plain-text certificate.
"""
from pathlib import Path
import argparse
from itertools import combinations
from math import comb

P = tuple(range(17))
N = 1 << 17
SHARED = tuple((1 << 16) | (7 << (3*i)) for i in range(5))


def demand(ok, why):
    if not ok:
        raise ValueError(why)


def bits(w):
    return tuple(i for i in P if (w >> i) & 1)


def load(path):
    def rows(name, n):
        for line in (path / name).read_text().splitlines():
            row = tuple(map(int, line.split()))
            demand(len(row) == n, (name, row))
            yield row

    def link(blocks):
        demand(len(blocks) == 20 and all(0 < x < N and x.bit_count() == 4 for x in blocks),
               'malformed link')
        demand(all((a & b).bit_count() <= 1 for a, b in combinations(blocks, 2)), 'repeated pair')
        return tuple(sorted(blocks))

    links = {i: link(r) for i, r in enumerate(rows('links.txt', 20), 1)}
    roots = {}
    masks = {}
    for i, b, _, *v in rows('roots', 18):
        demand(i in links and (i,b) not in roots and max(v) < 1<<16, (i,b))
        roots[i,b] = link(tuple(v) + SHARED)
    for i, b, m in rows('masks', 3):
        demand((i,b) not in masks and 0 <= m < 1<<16, (i,b,m))
        masks[i,b] = m
    demand(len(links) == 23 and len(roots) == 65 and roots.keys() == masks.keys(), 'input ids')
    return links, roots, masks


def adj(link):
    # Bipartite incidence graph. Points 0..16, block vertices 17..36.
    net = [[] for _ in range(37)]
    for j,w in enumerate(link, 17):
        for p in bits(w):
            net[p].append(j)
            net[j].append(p)
    return net


def image(w, p):
    return sum(1 << p[i] for i in bits(w))


def maps(src,dst):
    # Enumerate point bijections by synchronized refinement of the two incidence
    # graphs. Color IDs are shared between the graphs, including each new seed.
    a,b = adj(src), adj(dst)
    def rec(c,d):
        while True:
            palette = {}
            def refine(net,col):
                return [palette.setdefault((col[i],tuple(sorted(col[j] for j in ns))),len(palette))
                        for i,ns in enumerate(net)]
            u,v = refine(a,c),refine(b,d)
            if sorted(u) != sorted(v):
                return
            stable = len(palette) == len(set(c))
            c,d = u,v
            if stable:
                break
        classes = {}
        for i in P:
            classes.setdefault(c[i],[]).append(i)
        cell = min((z for z in classes.values() if len(z)>1),key=len,default=None)
        if cell is None:
            p = tuple(d.index(c[i]) for i in P)
            demand(sorted(p) == list(P) and tuple(sorted(image(w,p) for w in src)) == dst,'invalid map')
            yield p
            return
        i = cell[0]
        for j in P:
            if d[j] == c[i]:
                cc,dd = c.copy(),d.copy()
                cc[i] = dd[j] = len(palette)
                yield from rec(cc,dd)
    yield from rec([0]*17+[1]*20,[0]*17+[1]*20)


def order(rows):
    # Missing all rows forces y to be outside S whenever the mask avoids S.
    # Record one such implication per new point. At the end, the complement
    # of seen is itself a missed set, and contains every other missed set.
    seen = 0
    proof = []
    while True:
        old = seen
        for b,y,m,p in rows:
            if not (seen >> y) & 1 and not (m & ~seen):
                proof.append((b,y,m,p))
                seen |= 1 << y
        if seen == old:
            return proof, (N-1)^seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data',type=Path)
    parser.add_argument('certificate',type=Path)
    args = parser.parse_args()
    links,roots,masks = load(args.data)
    total = distinct = 0
    cert = []
    print('type  starts  maps  conditions  ordered  remaining after closure')
    dropped = []
    for t,target in links.items():
        rows = {}
        before = total
        for i,b in sorted(roots):
            if i != t:
                continue
            count = 0
            for p in maps(roots[i,b],target):
                rows.setdefault((b, p[16], image(masks[i,b],p)),p)
                count += 1
            demand(count,('no map',t,b))
            total += count
        distinct += len(rows)
        rules = sorted(((b,y,m,p) for (b,y,m),p in rows.items()),key=lambda z:(z[2].bit_count(),z))
        proof,remainder = order(rules)
        demand(remainder.bit_count() <= 6,('uncovered', t, bits(remainder)))
        print('%4d %7d %5d %11d %8d  %s' % (t,len(set(r[0] for r in rules)),total-before,len(rules),len(proof),bits(remainder)))
        cert.extend((t,b,*p) for b,y,m,p in proof[:11])
        for branch in sorted(set(r[0] for r in rules)):
            kept = [z for z in rules if z[0] != branch]
            _,miss = order(kept)
            demand(miss.bit_count() >= 7 and
                   not any((miss >> y) & 1 and not (miss & m) for _,y,m,_ in kept),
                   ('unexpected redundancy',t,branch))
            dropped.append((t,branch,miss))
    demand({r[:2] for r in cert} == roots.keys(),'unused start')
    args.certificate.write_text(''.join(' '.join(map(str,row))+'\n' for row in cert))
    print('maps',total,'distinct conditions',distinct,'ordered proof lines',len(cert))
    print('omitting each start leaves a missed set of size >= 7 in',len(dropped),'of 65 tests')
    print('covered subsets of size at least 7 across all types',23*sum(comb(17,k) for k in range(7,18)))


if __name__ == '__main__':
    main()
