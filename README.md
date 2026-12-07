# Universal Lower Bound for Tolerant Tverberg Numbers (Lean 4)

Standalone Lean 4 (`v4.35.0`) formalization unconditionally proving the explicit universal lower bound for tolerant Tverberg numbers:

$$N(d, k, t) \ge k(t + d + 1) - (d - 2) \qquad \text{for all } d \ge 2,\; k \ge 3,\; t \ge 1,$$

built from the planar base $N(2, k, t) \ge k(t + 3)$ and inductive hyperplane-and-apex lifting ($+(k - 1)$ per dimension), yielding the concrete flagship bounds

- $N(2, 3, 1) \ge 12$ (narrowing the gap against Soberón–Strausz's upper bound $13$ to $\{12, 13\}$),
- $N(3, 3, 1) \ge 14$,
- $N(2, 4, 1) \ge 16$,
- $N(2, 3, 2) \ge 15$.

Every proof in `Solution.lean` and `TolerantTverberg/` is purely conceptual (zero brute-force enumeration over colorings), uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and contains zero `sorry`, zero `native_decide`, and zero custom axioms.

## Problem statement and scope disclosures

For integers $d \ge 1$, $k \ge 2$, and $t \ge 0$, a finite set $P \subset \mathbb{R}^d$ of distinct points (`pts : Finset (Fin dim → ℝ)`) admits a $t$-tolerant $k$-part Tverberg partition (`HasTolerantTverbergPartition dim parts tol pts`) if there exists a $k$-coloring $P = P_1 \sqcup \dots \sqcup P_k$ such that for every subset $Y \subseteq P$ of cardinality at most $t$, the surviving convex hulls $\operatorname{conv}(P_i \setminus Y)$ share a common point. The tolerant Tverberg number $N(d, k, t)$ (`tolerantTverbergThreshold dim parts tol : ENat`) is the infimum of all cardinalities $n$ forcing every $n$-point finite subset of $\mathbb{R}^d$ to admit such a partition.

Three formalization scope boundaries deserve explicit note:

1. **Non-vacuity without formalizing finiteness upper bounds**: `tolerantTverbergThreshold` is defined as an `ENat` `sInf`, and Soberón–Strausz's (2012) general upper bound $N(d, k, t) \le (k - 1)(t + 1)(d + 1) + 1$ is not formalized in Lean here. To ensure complete non-vacuity independently of finiteness of the `ENat` infimum, [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) export the explicit finite distinct-point counterexample theorems (`exists_no_tolerant_tverberg_partition`, `exists_no_planar_tolerant_tverberg_partition`) and the direct `ℕ` threshold implication (`tolerant_tverberg_threshold_lower_bound`) alongside the `ENat` threshold inequalities (`tolerantTverbergThreshold_ge`, `planar_tolerantTverbergThreshold_ge`, and the four flagship bounds). Under $d \ge 2, k \ge 3, t \ge 1$, no `ℕ` subtraction truncates.
2. **Distinct point sets vs. strict general position**: Lean formalizes arbitrary finite sets of distinct points `Finset (Fin dim → ℝ)`, matching the standard definition of $N(d, k, t)$ in the literature. In Lean, distinctness is obtained by single-axis perturbation of Farkas-blocked multisets (`FarkasSeparation.lean`), and dimension lifting embeds the base set in a hyperplane with apex points on one axis (`HyperplaneLifting.lean`), so strict affine general position is not formalized inside Lean. Separately, the companion exact-integer script pinned at [`verify_tolerant_tverberg.py` (commit `57e102a`)](https://github.com/tomato414941/truth-mines/blob/57e102a2de144985e319f70228de7b0620ed47d6/experiments/tolerant-tverberg/verify_tolerant_tverberg.py) exhaustively checks an $11$-point strict-general-position planar witness for $(2, 3, 1)$ (all $165$ triples non-collinear and all $28{,}501$ unordered $3$-partitions ruled out) and checks strict $3\mathrm{D}$ general position of a $13$-point integer witness for $(3, 3, 1)$ (all $715$ quadruples non-coplanar) together with $20$ sample lifted $3\mathrm{D}$ Farkas certificates (not an exhaustive check of all $3\mathrm{D}$ partitions).
3. **Coloring representation**: `HasTolerantTverbergPartition` represents a $k$-partition via a function `color : (Fin dim → ℝ) → Fin parts` whose fibers partition `pts` into $k$ pairwise disjoint (possibly empty) classes. Allowing empty classes only makes the property easier to satisfy (and an empty surviving class has empty convex hull), so ruling out all colorings is equivalent to ruling out all $k$-partitions.

## Literature context and comparison

| Reference | Scope | Bound | Comparison with this work |
| :--- | :--- | :--- | :--- |
| Soberón & Strausz (2012), *DCG* 47(3), `doi:10.1007/s00454-011-9379-z` | Upper bound, all $d, k, t$ | $N(d, k, t) \le (k-1)(t+1)(d+1)+1$ | External upper bound ($N(2,3,1) \le 13$, narrowed to $\{12,13\}$) |
| Mulzer & Stein (2014), *IJCGA* 24(4), `arXiv:1306.3452` + Asada et al. (2018) lifting | Exact $d=1$; lifted to $d \ge 2$ | $N(1,k,t) = k(t+2)-1$; lifted $k(t+d+1)-d$ | Our bound uniformly beats lifted Mulzer–Stein by $+2$ everywhere |
| Soberón (2015), *Combinatorica* 35(2), `arXiv:1204.1202` | Explicit lower bound, all $d, k, t$ | $N(d, k, t) \ge k(t + \lfloor d/2 \rfloor + 1)$ | Strictly improved for every $d \ge 2, k \ge 3, t \ge 1$ |
| García-Colín, Raggi & Roldán-Pensado (2017), *DCG* 58(3), `arXiv:1606.01559` | Fixed-$(d,k)$ asymptotic upper bound | $N(d, k, t) = kt + o(t)$ (sharpened to $kt + \widetilde{O}(\sqrt{t})$ in Soberón 2018) | Asymptotic upper context |
| Bereg & Haghpanah (2020), *DAM* 283, `arXiv:2002.09660` | Explicit planar lower bound ($d=2$) | $N(2, k, t) \ge k(t+2) + \min(t, \lfloor k/2 \rfloor)$ (and $N(2,2,2)=10$) | Strictly improved for every $k \ge 3, t \ge 1$ ($N(2,3,1): 10 \to 12$, $N(2,4,1): 13 \to 16$, $N(2,3,2): 13 \to 15$) |
| **Lopez & Soberón (Sept 2026)**, `arXiv:2609.24775v1`, Theorem 10 | Non-explicit asymptotic lower bound, $d, k \ge 2, t \ge 1$ | $N(d, k, t) \ge kt + c_{d,k} t^{1/2 - 1/(2d)}$ | **Unbounded sublinear-in-$t$ excess over the common leading term $kt$ eventually exceeds our $kt + C(d, k)$ bound for each fixed $(d, k)$ as $t \to \infty$**; constant $c_{d,k} > 0$ is non-explicit |
| **This work** | Explicit universal lower bound, all $d \ge 2, k \ge 3, t \ge 1$ | $N(d, k, t) \ge k(t + d + 1) - (d - 2)$ (planar $k(t+3)$) | Strictly improves Bereg–Haghpanah (2020) in $d = 2$ ($k \ge 3, t \ge 1$), Soberón (2015), and lifted Mulzer–Stein (2014) across all $d \ge 2, k \ge 3, t \ge 1$ |

Auxiliary arithmetic proofs of the strict improvements over Soberón (2015), Bereg–Haghpanah (2020), and lifted Mulzer–Stein bounds are included in [`TolerantTverberg/Main.lean`](TolerantTverberg/Main.lean).

## Proof architecture

1. **Definitions and threshold bridge ([`TolerantTverberg/ChallengeDefs.lean`](TolerantTverberg/ChallengeDefs.lean), [`TolerantTverberg/Defs.lean`](TolerantTverberg/Defs.lean))**:
   Defines `HasTolerantTverbergPartition` and `tolerantTverbergThreshold`, proves subset monotonicity (`hasTolerantTverbergPartition_mono`), and proves the witness-to-threshold bridges in both `ℕ` (`card_gt_of_no_tolerant_tverberg_partition`) and `ENat` (`tolerantTverbergThreshold_ge_of_witness`).
2. **Farkas separation and perturbation stability ([`TolerantTverberg/FarkasSeparation.lean`](TolerantTverberg/FarkasSeparation.lean))**:
   Proves that balanced affine functionals with strictly positive lower-bound sum rule out a common convex-hull intersection (`not_nonempty_iInter_convexHull_of_farkas`), proves reusable single-vertex and two-vertex face-killing lemmas (`farkas_of_vertex_face`, `farkas_of_edge_face`) and linear pullback (`farkas_of_pullbackMatrix`), and establishes the **Perturbation Stability Lemma** (`exists_finset_witness_of_indexed_blocked`), shifting any Farkas-blocked indexed multiset in $\mathbb{R}^d$ ($d \ge 1$) along a single coordinate axis to obtain a genuine `Finset` of distinct points.
3. **Planar parabola construction ([`TolerantTverberg/PlanarParabola.lean`](TolerantTverberg/PlanarParabola.lean))**:
   Covers all planar parameters $k \ge 3, t \ge 1$ except $(3, 1)$ (`exists_planar_parabola_witness`). Distributes $k(t + 3) - 1$ points round-robin over $2t + 3$ integer points $(r, r^2)$ on $y = x^2$. Because $k(t + 3) - 1 \le (2t + 3)(k - 1)$, every cluster has size at most $k - 1$, so every color class hitting a vertex leaves another color class avoiding it. Pigeonhole gives a color class of size at most $t + 2$; deleting $t$ points isolates either $\emptyset$, a single vertex, or (by `exists_adjacent_in_odd_cycle`) an adjacent edge of the convex $(2t + 3)$-gon, each certified by an explicit tangent, chord, or roof functional.
4. **Planar regular-pentagon construction ([`TolerantTverberg/PentagonLowerBound.lean`](TolerantTverberg/PentagonLowerBound.lean))**:
   Covers the exceptional corner $(d, k, t) = (2, 3, 1)$ (`exists_planar_pentagon_witness`, proving $N(2, 3, 1) \ge 12$). Places two copies at each vertex of the unit regular pentagon plus one copy at the origin; every $3$-coloring admits a single-point deletion yielding an empty class, a supporting vertex or edge face, or a $\mathbb{Z}_5$-rotated copy (`farkas_pentagon_chord_rotated`) of a single exact chord-triple Farkas certificate (`farkas_pentagon_chord_canonical`).
5. **Hyperplane-and-apex dimension lifting ([`TolerantTverberg/HyperplaneLifting.lean`](TolerantTverberg/HyperplaneLifting.lean))**:
   Proves `exists_lifted_witness`: embedding any $m$-point witness from $\mathbb{R}^d$ into $\{x_{d+1} = 0\} \subset \mathbb{R}^{d+1}$ and adding $k - 1$ strictly positive apex points increases witness size by $k - 1$ via a convex shadow projection (adapting the hyperplane-lifting idea of Asada et al. 2018 / de Longueville).
6. **Universal assembly ([`TolerantTverberg/Main.lean`](TolerantTverberg/Main.lean))**:
   Combines the planar base with induction on $d - 2$ lifts to establish all nine compared headline theorems and the auxiliary strict-improvement arithmetic inequalities.

## Compared headline theorems

[`comparator.json`](comparator.json) compares nine public theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean):

- `TolerantTverberg.exists_no_planar_tolerant_tverberg_partition` — Planar witness of cardinality $k(t + 3) - 1$ for all $k \ge 3, t \ge 1$.
- `TolerantTverberg.exists_no_tolerant_tverberg_partition` — Universal witness of cardinality $k(t + d + 1) - (d - 1)$ for all $d \ge 2, k \ge 3, t \ge 1$.
- `TolerantTverberg.tolerant_tverberg_threshold_lower_bound` — Direct `ℕ` threshold bound $k(t + d + 1) - (d - 2) \le \text{targetCard}$.
- `TolerantTverberg.tolerantTverbergThreshold_ge` — Universal `ENat` threshold bound $N(d, k, t) \ge k(t + d + 1) - (d - 2)$.
- `TolerantTverberg.planar_tolerantTverbergThreshold_ge` — Planar `ENat` threshold bound $N(2, k, t) \ge k(t + 3)$.
- `TolerantTverberg.planar_triple_unit_tolerance_lower_bound` — Concrete bound $N(2, 3, 1) \ge 12$.
- `TolerantTverberg.spatial_triple_unit_tolerance_lower_bound` — Concrete bound $N(3, 3, 1) \ge 14$.
- `TolerantTverberg.planar_quadruple_unit_tolerance_lower_bound` — Concrete bound $N(2, 4, 1) \ge 16$.
- `TolerantTverberg.planar_triple_double_tolerance_lower_bound` — Concrete bound $N(2, 3, 2) \ge 15$.

## Repository layout

| File | Role |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Self-contained Mathlib-only definitions and the nine compared headline theorems |
| [`Solution.lean`](Solution.lean) | Solution root importing `TolerantTverberg` for Palomar Comparator |
| [`TolerantTverberg.lean`](TolerantTverberg.lean) | Library root re-exporting all modules |
| [`TolerantTverberg/ChallengeDefs.lean`](TolerantTverberg/ChallengeDefs.lean) | Byte-identical header and core definitions mirroring `Challenge.lean` |
| [`TolerantTverberg/Defs.lean`](TolerantTverberg/Defs.lean) | Subset monotonicity and witness-to-threshold lower-bound bridges |
| [`TolerantTverberg/FarkasSeparation.lean`](TolerantTverberg/FarkasSeparation.lean) | Farkas separation, face-killing lemmas, pullback, and perturbation stability |
| [`TolerantTverberg/PlanarParabola.lean`](TolerantTverberg/PlanarParabola.lean) | Planar parabola cluster construction for $(k, t) \neq (3, 1)$ |
| [`TolerantTverberg/PentagonLowerBound.lean`](TolerantTverberg/PentagonLowerBound.lean) | Conceptual $\mathbb{Z}_5$-symmetric regular-pentagon proof of $N(2, 3, 1) \ge 12$ |
| [`TolerantTverberg/HyperplaneLifting.lean`](TolerantTverberg/HyperplaneLifting.lean) | Hyperplane-and-apex dimension lifting ($+(k - 1)$ per dimension) |
| [`TolerantTverberg/Main.lean`](TolerantTverberg/Main.lean) | Universal assembly, flagship bounds, and strict prior-art comparison theorems |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata (`v0.4`) |

## Verification

Build the full library and run Palomar Comparator locally (requires Lean `v4.35.0` and `bwrap`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
