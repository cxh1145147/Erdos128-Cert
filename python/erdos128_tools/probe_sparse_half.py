#!/usr/bin/env python3
"""Probe triangle-freeness and the exact sparse-half minimum for small witnesses.

For each graph G on n vertices, computes:
  - whether G is triangle-free;
  - min_{|V'| = floor(n/2)} e(G[V']) exactly (by exhaustive enumeration);
  - the ratio min_edges / n^2.
"""

from __future__ import annotations

from itertools import combinations


def is_triangle_free(n: int, edges: set[tuple[int, int]]) -> bool:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        for v in adj[u]:
            if v > u and adj[u] & adj[v]:
                return False
    return True


def min_half_edges(n: int, edges: list[tuple[int, int]]) -> int:
    k = n // 2
    best = None
    for subset in combinations(range(n), k):
        s = set(subset)
        count = sum(1 for u, v in edges if u in s and v in s)
        if best is None or count < best:
            best = count
    return best if best is not None else 0


def cycle_c5() -> tuple[int, list[tuple[int, int]]]:
    n = 5
    return n, [(i, (i + 1) % n) for i in range(n)]


def blowup_c5(k: int) -> tuple[int, list[tuple[int, int]]]:
    n = 5 * k
    edges = []
    for part in range(5):
        nxt = (part + 1) % 5
        for a in range(k):
            for b in range(k):
                edges.append((part * k + a, nxt * k + b))
    return n, edges


def petersen() -> tuple[int, list[tuple[int, int]]]:
    # Outer 5-cycle 0..4, inner pentagram 5..9, spokes i -- i+5.
    edges = [(i, (i + 1) % 5) for i in range(5)]
    edges += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    edges += [(i, i + 5) for i in range(5)]
    return 10, edges


def clebsch() -> tuple[int, list[tuple[int, int]]]:
    # Folded 5-cube on F_2^4: u ~ v iff Hamming distance is 1 or 4.
    n = 16
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            d = bin(u ^ v).count("1")
            if d in (1, 4):
                edges.append((u, v))
    return n, edges


def main() -> int:
    graphs = {
        "C5": cycle_c5(),
        "blowupC5(2)": blowup_c5(2),
        "Petersen": petersen(),
        "Clebsch": clebsch(),
    }
    all_ok = True
    for name, (n, edges) in graphs.items():
        if len(set(edges)) != len(edges):
            raise ValueError(f"{name}: duplicate edges")
        tf = is_triangle_free(n, set(edges))
        m = min_half_edges(n, edges)
        ratio = m / (n * n)
        print(
            f"{name:12s} n={n:2d} m={len(edges):3d} "
            f"triangle_free={tf} min_half_edges={m:2d} ratio={ratio:.6f}"
        )
        all_ok = all_ok and tf
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
