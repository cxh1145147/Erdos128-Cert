# Primary-Source Literature Excerpts and Versioned Comparison Records

This document archives the primary-source theorem statements and versioned external records cited in `paper/erdos128_bound43.tex` (Section 1.2, Table 1, and Appendix C), retrieved and cross-checked on 2026-12-28. External projects are summarized solely from their published records and were not recompiled in this repository.

## 1. Classical Published Papers

- **Erdős, Faudree, Rousseau, Schelp (1994)** — *A local density condition for triangles*, Discrete Mathematics 127(1–3):153–161, DOI `10.1016/0012-365X(92)00474-6`.
  - Introduces the $(\alpha, \beta)$ local-density problem for $\lfloor \alpha n \rfloor$-vertex subsets in triangle-free graphs.
  - Razborov (2022, `arXiv:2104.09406`, Section 1) summarizes: *"`[EFRS94]` proved that $\beta(G) \le 1/30$."*
  - `erdosproblems.com/128` also records their general bound $\alpha^3 n^2 / 2$ (giving $1/16$ at $\alpha = 1/2$).

- **Krivelevich (1995)** — *On the edge distribution in triangle-free graphs*, J. Combin. Theory Ser. B 63(2):245–260, DOI `10.1006/jctb.1995.1018`.
  - **Theorem 1**: improves the global sparse-half bound to $1/36$.
  - **Theorem 3**: establishes the exact $1/50$ conjecture for regular triangle-free graphs of degree at least $\frac{2}{5}n$ (cf. Razborov 2022, Section 1).

- **Keevash & Sudakov (2006)** — *Sparse halves in triangle-free graphs*, J. Combin. Theory Ser. B 96(4):614–620, DOI `10.1016/j.jctb.2005.11.003`.
  - **Theorem 1.1** (p. 615): removes Krivelevich's regularity assumption and resolves Erdős's exact $1/50$ sparse-half conjecture for triangle-free graphs with $e(G) \ge n^2/5$ (average degree $\ge \frac{2}{5}n$).
  - **Proposition 1.2** (p. 615): proves the exact $1/50$ conjecture for triangle-free graphs with $e(G) \le n^2/12$ ($\mu \le 1/12$).

- **Norin & Yepremyan (2015)** — *Sparse halves in dense triangle-free graphs*, J. Combin. Theory Ser. B 115:1–25, DOI `10.1016/j.jctb.2015.04.006`, `arXiv:1311.5818`.
  - **Theorem 1.1**: *"Every triangle-free graph on $n$ vertices with minimum degree at least $\frac{5}{14}n$ contains a set of $\lfloor n/2 \rfloor$ vertices that spans at most $n^2/50$ edges."*
  - **Theorem 1.2**: *"There exists $\gamma > 0$ such that every triangle-free graph on $n$ vertices with at least $(\frac{1}{5} - \gamma)n^2$ edges contains a set of $\lfloor n/2 \rfloor$ vertices that spans at most $n^2/50$ edges."*
  - **Definition 4.1**: *"Given graphs $G$ and $H$ of orders $n$ and $k$ respectively, we say that $G$ can be $\varepsilon$-approximated by $H$, if there exists a partition $\mathcal{V} = \{V_1, \dots, V_k\}$ of $V(G)$ such that $||V_i| - n/k| \le \varepsilon n$ for all $i = 1, \dots, k$, and $e(G \triangle H_{\mathcal{V}}) \le \varepsilon n^2$."*
  - **Theorem 6.3**: *"There exists $\delta > 0$ such that any triangle-free graph $G$ on $n$ vertices which can be $\delta$-approximated by the Petersen graph has a sparse half."*

- **Razborov (2022)** — *More about sparse halves in triangle-free graphs*, Sbornik: Mathematics 213(1):109–128, DOI `10.1070/SM9615`, `arXiv:2104.09406` (Section 3, with $\beta(G)$ normalized via infinite blow-ups and $\alpha(G)$ normalized by $n$).
  - **Theorem 3.2**: *"For any triangle-free graph $G$, $\beta(G) \le \frac{27}{1024}$."*
  - **Theorem 3.4**: *"Conjecture 1 is true for any triangle-free graph with $\rho(G) \le \rho_0 \stackrel{\mathrm{def}}{=} \frac{33 - \sqrt{161}}{116}$."* (Equivalently $\mu(G) \le \frac{33 - \sqrt{161}}{232} \approx 0.087549$.)
  - **Theorem 3.6**: *"For any triangle-free graph $G$ with $\alpha(G) \ge 3/8$ [under the Section 2 standing assumption $\alpha(G) \le 1/2$; $\alpha(G) \ge 1/2$ gives $\beta(G) = 0$ immediately] we have $\beta(G) \le \frac{1}{2}\alpha(G)(\frac{1}{2} - \alpha(G))$."*
  - **Corollary 3.7**: *"Conjecture 1 is true for any triangle-free graph with $\alpha(G) \ge 2/5$."*
  - **Theorem 3.8**: *"Conjecture 1 is true for any triangle-free graph of girth $\ge 5$."*

## 2. Versioned Records for Online Databases and December 2026 Formalizations

- **`ErdosProblems128`** — https://www.erdosproblems.com/128 (accessed 2026-12-28).
  - Problem statement ($250 prize): *"Let $G$ be a graph with $n$ vertices such that every induced subgraph on $\ge \lfloor n/2 \rfloor$ vertices has more than $n^2/50$ edges. Must $G$ contain a triangle?"*
  - Notes extremal tightness of $C_5$ and Petersen blow-ups and summarizes `[EFRS94]`, `[Kr95]`, `[KeSu06]`, `[NoYe15]`, and `[Ra22]`.

- **`FormalConjectures128`** — `google-deepmind/formal-conjectures`, file `FormalConjectures/ErdosProblems/128.lean`, pinned at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234` (2026-12-05, PR #9273).
  - Defines `Erdos128.erdos_128`:
    ```lean
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3
    ```
  - Also records solved variant `Erdos128.erdos_128.variants.constant_39` linking `https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000057&version=1`.

- **`Wiseman2026`** — Palomar Registry `PALOMAR-2026-12-04-000057` v1 (`published_at: 2026-12-04T16:07:21Z`, `trust.level: high`, API `https://data.palomar-registry.org/api/v1/results?id=PALOMAR-2026-12-04-000057`).
  - Pinned source: `wiseguy325/formal-conjectures` commit `def2cb9d10dc1b53c45e0ac7fe21f18be63f0fd9` (`artifact_tree_sha256: 6f44b5f72ae45c3c7996afa4333e081dca2fdcb5026d5210ce7c827d62551bd4`).
  - Theorem: `Erdos128.erdos_128_constant_39` — unconditional all-finite-$n$ $1/39$ sparse-half bound using 8-slice exact rational 6-vertex homomorphism-flag certificates checked in the Lean 4 kernel with standard axioms only.

- **`Sonny2026`** — Go Check Yourself `gcy-erdos128-phase3-v1-rc10`, version `v1.0.0-rc10` (`2026-12-08`), DOI `10.5281/zenodo.24990284`, SHA-256 `45cde394...9ad34ecf`, URL `https://gocheckyourself.org/reports/gcy-erdos128-phase3-v1-rc10/`.
  - Reported scope: *"Packages a zero-Mathlib Lean v4.36.0 proof that every triangle-free graph on $n$ vertices has a set of $\lfloor n/2 \rfloor$ vertices spanning at most $(253/10000)n^2$ edges, PROVED across 410 canonical 8-vertex hosts... The conjectured 1/50 bound and Phase-4 Mathlib glue wrapper remain OPEN."*

- **`Eriksson2026`** — AIRR `ARR-2026-29E9M584AC9CT82C` v1 (`2026-12-04T03:52:47Z`), DOI `10.5281/zenodo.24827789`, GitHub `lluiseriksson/erdos128-matching-intersection` `v1.0.1`, URL `https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/`.
  - Reported scope: $31/1250 = 0.0248$ for all $n \ge 1$ via a $560.4$ KB exact rational $N=8$ $V^\top V$ certificate audited in zero-float Python (`410/410 < 0`), paired with $23$ standalone Lean 4.36.0 theorems (standard axioms; not an end-to-end graph theorem).

- **`Nunez2026`** — `Jotanune/erdos-128-formalization` release `v2.0.0` (`published_at: 2026-12-12T18:53:27Z`, commit `d26e5a482204e59e8509d5843cd43778425c6415`, Zenodo DOI `10.5281/zenodo.25121164`, Lean 4.21.0).
  - Global theorems (`v2/formal/src/Bound23/Final.lean`): `L128.Bound23.original` (weighted $< 23/1000$), `L128.Bound23.finite_strict` ($n > 0$, `1000 * e < 23 * n^2`), and `L128.Bound23.finite_weak` (all finite $n$, `1000 * e <= 23 * n^2`).
  - Companion low-density theorem (`v2/formal/src/Density/Main.lean`): `L128.Density.ordinary` ($n > 0$ and `80000 * e(H) <= 7751 * n^2` $\Rightarrow$ $\exists D$ of size $\lfloor n/2 \rfloor$ with `50 * e(H[D]) < n^2`).
  - Archived axiom output (`v2/reference/print-axioms.txt`): explicitly lists `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]` for `L128.Bound23.original`, `finite_strict`, `finite_weak`, and `L128.Density.ordinary`.
