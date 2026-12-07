module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Universal Lower Bound for Tolerant Tverberg Numbers

For integers `d ≥ 1`, `k ≥ 2`, and `t ≥ 0`, the tolerant Tverberg number `N(d, k, t)` is the
smallest positive integer `n` such that every finite set `P ⊂ ℝ^d` of `n` distinct points admits a
`k`-partition `P = P₁ ⊔ … ⊔ Pₖ` whose surviving convex hulls still share a common point after
deleting any subset `Y ⊆ P` of cardinality at most `t`.

This challenge states the unconditional lower bound proved in Lean 4:

  `N(d, k, t) ≥ k(t + d + 1) - (d - 2)`   for all `d ≥ 2`, `k ≥ 3`, `t ≥ 1`,

built from the planar base `N(2, k, t) ≥ k(t + 3)` and inductive hyperplane-and-apex lifting
(`+(k - 1)` per dimension). Specifically, `comparator.json` checks nine headline theorems:

1. `exists_no_planar_tolerant_tverberg_partition` and `exists_no_tolerant_tverberg_partition`:
   explicit finite distinct-point counterexamples `pts : Finset (Fin dim → ℝ)` of cardinality
   `parts * (tol + 3) - 1` in `ℝ^2` and `parts * (tol + dim + 1) - (dim - 1)` in `ℝ^dim`.
2. `tolerant_tverberg_threshold_lower_bound`: direct `ℕ`-valued threshold implication showing that
   any finite cardinality `targetCard : ℕ` forcing a `tol`-tolerant `parts`-part Tverberg partition
   for all `targetCard`-point sets in `ℝ^dim` satisfies `parts * (tol + dim + 1) - (dim - 2) ≤ targetCard`.
3. `tolerantTverbergThreshold_ge` and `planar_tolerantTverbergThreshold_ge`: the corresponding
   `ENat` threshold lower bounds `N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)` and
   `N(2, parts, tol) ≥ parts * (tol + 3)`.
4. `planar_triple_unit_tolerance_lower_bound`, `spatial_triple_unit_tolerance_lower_bound`,
   `planar_quadruple_unit_tolerance_lower_bound`, and `planar_triple_double_tolerance_lower_bound`:
   concrete flagship instances `N(2, 3, 1) ≥ 12`, `N(3, 3, 1) ≥ 14`, `N(2, 4, 1) ≥ 16`, and
   `N(2, 3, 2) ≥ 15`.

**Non-vacuity and scope disclosures:**
- *Finiteness of `tolerantTverbergThreshold`*: `tolerantTverbergThreshold` is defined as an `ENat`
  `sInf`, and Soberón and Strausz's (2012) general upper bound
  `N(d, k, t) ≤ (k - 1)(t + 1)(d + 1) + 1` is not formalized in Lean here. Exporting the explicit
  finite-witness theorems (`exists_no_tolerant_tverberg_partition`,
  `exists_no_planar_tolerant_tverberg_partition`) and the direct `ℕ` implication
  (`tolerant_tverberg_threshold_lower_bound`) directly guarantees non-vacuity independently of
  finiteness of the `ENat` infimum. Under `2 ≤ dim`, `3 ≤ parts`, `1 ≤ tol`, no `ℕ` subtraction in
  `parts * (tol + dim + 1) - (dim - 1)` or `parts * (tol + dim + 1) - (dim - 2)` truncates.
- *Distinct point sets vs. strict general position*: Lean formalizes finite sets of distinct points
  `Finset (Fin dim → ℝ)`, matching the standard definition of `N(d, k, t)`; strict affine general
  position is not formalized in Lean here. Separately, the pinned companion exact-integer script
  (`tomato414941/truth-mines` commit `57e102a`, `experiments/tolerant-tverberg/verify_tolerant_tverberg.py`)
  exhaustively checks an 11-point strict-general-position planar witness for `(2, 3, 1)` (all 165
  triples non-collinear and all 28,501 unordered 3-partitions ruled out) and checks strict 3D
  general position of a 13-point integer witness for `(3, 3, 1)` (all 715 quadruples non-coplanar)
  together with 20 sample lifted 3D Farkas certificates (not an exhaustive 3D partition check).
- *Literature positioning*: This explicit bound strictly improves the three named explicit lower
  bounds across their proved ranges — Bereg–Haghpanah (2020, `arXiv:2002.09660`) for every
  `k ≥ 3, t ≥ 1` in `d = 2`, Soberón (2015, `arXiv:1204.1202`) for every `d ≥ 2, k ≥ 3, t ≥ 1`,
  and lifted Mulzer–Stein (2014, `arXiv:1306.3452`) by a uniform `+2` for every
  `d ≥ 2, k ≥ 3, t ≥ 1` — narrowing `N(2, 3, 1)` against Soberón–Strausz (2012) to `{12, 13}`
  (compare also García-Colín–Raggi–Roldán-Pensado 2017, `arXiv:1606.01559`, for upper bounds
  `kt + o(t)`). For fixed `(d, k)` as `t → ∞`, the non-explicit asymptotic lower bound
  `N(d, k, t) ≥ kt + c_{d,k} t^{1/2 - 1/(2d)}` of Lopez and Soberón (`arXiv:2609.24775v1`,
  September 2026, Theorem 10) has an unbounded sublinear-in-`t` excess over the common leading
  term `kt` and therefore eventually exceeds our bound `kt + (k(d + 1) - (d - 2))`.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- A finite point configuration `pts` in `ℝ^dim` admits a `tol`-tolerant `parts`-part Tverberg
partition if there is a `parts`-coloring of `pts` such that after deleting any subset of at most
`tol` points from `pts`, the convex hulls of the surviving color classes still share a common point. -/
def HasTolerantTverbergPartition (dim parts tol : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ color : (Fin dim → ℝ) → Fin parts,
    ∀ deleted : Finset (Fin dim → ℝ), deleted ⊆ pts → deleted.card ≤ tol →
      (⋂ part : Fin parts,
        convexHull ℝ
          ((pts.filter fun pt => pt ∉ deleted ∧ color pt = part : Finset (Fin dim → ℝ)) :
            Set (Fin dim → ℝ))).Nonempty

/-- The exact tolerant Tverberg number `N(dim, parts, tol)` as an `ENat`: the least cardinality `n`
such that every `n`-point finite subset of `ℝ^dim` admits a `tol`-tolerant `parts`-part Tverberg
partition. -/
noncomputable def tolerantTverbergThreshold (dim parts tol : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        HasTolerantTverbergPartition dim parts tol pts}

section HeadlineTheorems

/-- **Complete planar lower-bound witness**: for all `parts ≥ 3` and `tol ≥ 1`, there exists a
finite set of `parts * (tol + 3) - 1` distinct points in `ℝ^2` admitting no `tol`-tolerant
`parts`-part Tverberg partition (combining the parabola family for `(parts, tol) ≠ (3, 1)` and the
regular-pentagon construction for `(3, 1)`). -/
theorem exists_no_planar_tolerant_tverberg_partition (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ∃ pts : Finset (Fin 2 → ℝ),
      pts.card = parts * (tol + 3) - 1 ∧ ¬ HasTolerantTverbergPartition 2 parts tol pts := by
  sorry

/-- **Universal counterexample existence**: for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`, there
exists a finite set of `parts * (tol + dim + 1) - (dim - 1)` distinct points in `ℝ^dim` admitting
no `tol`-tolerant `parts`-part Tverberg partition. -/
theorem exists_no_tolerant_tverberg_partition (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ∃ pts : Finset (Fin dim → ℝ),
      pts.card = parts * (tol + dim + 1) - (dim - 1) ∧
      ¬ HasTolerantTverbergPartition dim parts tol pts := by
  sorry

/-- **Universal tolerant Tverberg threshold lower bound (in `ℕ`)**: any cardinality `targetCard`
guaranteeing a `tol`-tolerant `parts`-part Tverberg partition for all `targetCard`-point subsets of
`ℝ^dim` (`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`) satisfies
`parts * (tol + dim + 1) - (dim - 2) ≤ targetCard`. -/
theorem tolerant_tverberg_threshold_lower_bound (dim parts tol targetCard : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol)
    (hAll : ∀ pts : Finset (Fin dim → ℝ),
      pts.card = targetCard → HasTolerantTverbergPartition dim parts tol pts) :
    parts * (tol + dim + 1) - (dim - 2) ≤ targetCard := by
  sorry

/-- **Universal tolerant Tverberg threshold lower bound (in `ENat`)**:
`N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)` for all `dim ≥ 2`, `parts ≥ 3`, and
`tol ≥ 1`. -/
theorem tolerantTverbergThreshold_ge (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ((parts * (tol + dim + 1) - (dim - 2) : ℕ) : ENat) ≤
      tolerantTverbergThreshold dim parts tol := by
  sorry

/-- **Planar threshold lower bound**: `N(2, parts, tol) ≥ parts * (tol + 3)` for all `parts ≥ 3`
and `tol ≥ 1`. -/
theorem planar_tolerantTverbergThreshold_ge (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ((parts * (tol + 3) : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 parts tol := by
  sorry

/-- **Flagship planar bound**: `N(2, 3, 1) ≥ 12` (narrowing `N(2, 3, 1)` against Soberón–Strausz's
upper bound `13` to `{12, 13}`). -/
theorem planar_triple_unit_tolerance_lower_bound :
    ((12 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 1 := by
  sorry

/-- **Flagship spatial bound**: `N(3, 3, 1) ≥ 14`. -/
theorem spatial_triple_unit_tolerance_lower_bound :
    ((14 : ℕ) : ENat) ≤ tolerantTverbergThreshold 3 3 1 := by
  sorry

/-- **Flagship planar 4-part bound**: `N(2, 4, 1) ≥ 16`. -/
theorem planar_quadruple_unit_tolerance_lower_bound :
    ((16 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 4 1 := by
  sorry

/-- **Flagship planar double-tolerance bound**: `N(2, 3, 2) ≥ 15`. -/
theorem planar_triple_double_tolerance_lower_bound :
    ((15 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 2 := by
  sorry

end HeadlineTheorems

end TolerantTverberg
