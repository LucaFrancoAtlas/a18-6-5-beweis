import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))  # Pfade relativ zum Repo-Ordner
# Restgraphen (leave) einer 20-Block-Paarpackung auf 17 Punkten: 16 Kanten, Grad 1+3d, Summe d = 5.
import itertools, json, sys
from pynauty import Graph, certificate

def partitions(total, maxpart=5):
    if total == 0: yield []; return
    for p in range(min(total, maxpart), 0, -1):
        for rest in partitions(total - p, p): yield [p] + rest

def canon(edges):
    adj = {i: [] for i in range(17)}
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    return certificate(Graph(17, adjacency_dict=adj))

classes = {}
for part in partitions(5):
    k = len(part)
    core = list(range(k)); dd = {i: part[i] for i in core}
    cpairs = list(itertools.combinations(core, 2))
    for mask in range(1 << len(cpairs)):
        E = [cpairs[j] for j in range(len(cpairs)) if mask >> j & 1]
        degK = {i: sum(i in e for e in E) for i in core}
        need = {i: 1 + 3 * dd[i] - degK[i] for i in core}
        if any(v < 0 for v in need.values()): continue
        pend = sum(need.values()); rest = 17 - k - pend
        if rest < 0 or rest % 2: continue
        edges = list(E); nxt = k
        for i in core:
            for _ in range(need[i]): edges.append((i, nxt)); nxt += 1
        while nxt < 17: edges.append((nxt, nxt + 1)); nxt += 2
        assert len(edges) == 16
        degs = [sum(v in e for e in edges) for v in range(17)]
        assert all(d % 3 == 1 for d in degs)
        classes.setdefault(canon(edges), (part, edges))
print("Restgraph-Klassen:", len(classes))
from collections import Counter
print(Counter("+".join(map(str, p)) for p, e in classes.values()))
json.dump([[p, [[a + 1, b + 1] for a, b in e]] for p, e in classes.values()], open("restgraphen.json", "w"))
