module

public import TolerantTverberg.PlanarParabola
public import TolerantTverberg.PentagonLowerBound
public import TolerantTverberg.HyperplaneLifting
import Mathlib.Tactic.Linarith

/-!
# Universal Lower Bound for Tolerant Tverberg Numbers

This module combines the planar parabola construction (`PlanarParabola.lean`), the planar regular
pentagon construction for `(d, k, t) = (2, 3, 1)` (`PentagonLowerBound.lean`), and the
hyperplane-and-apex dimension-lifting theorem (`HyperplaneLifting.lean`) to prove the universal
lower bound

  `N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)`

for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`, together with the flagship concrete instances
`N(2, 3, 1) ≥ 12`, `N(3, 3, 1) ≥ 14`, `N(2, 4, 1) ≥ 16`, `N(2, 3, 2) ≥ 15`, and strict
improvements over Soberón's lower bound, Bereg–Haghpanah's planar lower bound, and lifted
Mulzer–Stein bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- Complete planar lower-bound witness: for all `parts ≥ 3` and `tol ≥ 1`, there exists a finite
set of `parts * (tol + 3) - 1` distinct points in `ℝ^2` with no `tol`-tolerant `parts`-part
Tverberg partition. -/
theorem exists_no_planar_tolerant_tverberg_partition (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ∃ pts : Finset (Fin 2 → ℝ),
      pts.card = parts * (tol + 3) - 1 ∧ ¬ HasTolerantTverbergPartition 2 parts tol pts := by
  by_cases hCorner : parts = 3 ∧ tol = 1
  · rcases hCorner with ⟨rfl, rfl⟩
    exact exists_planar_pentagon_witness
  · exact exists_planar_parabola_witness parts tol hParts hTol hCorner

/-- Inductive helper in `extra = dim - 2`: produces a witness of cardinality
`parts * (tol + (extra + 2) + 1) - (extra + 1)` in `ℝ^(extra + 2)`. -/
theorem exists_no_tolerant_tverberg_partition_offset (extra parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ∃ pts : Finset (Fin (extra + 2) → ℝ),
      pts.card = parts * (tol + (extra + 2) + 1) - (extra + 1) ∧
      ¬ HasTolerantTverbergPartition (extra + 2) parts tol pts := by
  induction extra with
  | zero =>
    simpa using exists_no_planar_tolerant_tverberg_partition parts tol hParts hTol
  | succ base ih =>
    rcases exists_lifted_witness (by omega : 1 ≤ parts) ih with ⟨ptsLifted, hCard, hNoPart⟩
    refine ⟨ptsLifted, ?_, hNoPart⟩
    have hEqCard :
        parts * (tol + (base + 2) + 1) - (base + 1) + (parts - 1) =
          parts * (tol + (base + 1 + 2) + 1) - (base + 1 + 1) := by
      have hMul : 3 * (tol + (base + 2) + 1) ≤ parts * (tol + (base + 2) + 1) :=
        Nat.mul_le_mul_right _ hParts
      have hDist :
          parts * (tol + (base + 1 + 2) + 1) =
            parts * (tol + (base + 2) + 1) + parts := by
        have hArg : tol + (base + 1 + 2) + 1 = (tol + (base + 2) + 1) + 1 := by omega
        rw [hArg, Nat.mul_add, Nat.mul_one]
      omega
    exact hCard.trans hEqCard

/-- Universal counterexample existence: for all `dim ≥ 2`, `parts ≥ 3`, and `tol ≥ 1`, there exists
a finite set of `parts * (tol + dim + 1) - (dim - 1)` distinct points in `ℝ^dim` with no
`tol`-tolerant `parts`-part Tverberg partition. -/
theorem exists_no_tolerant_tverberg_partition (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ∃ pts : Finset (Fin dim → ℝ),
      pts.card = parts * (tol + dim + 1) - (dim - 1) ∧
      ¬ HasTolerantTverbergPartition dim parts tol pts := by
  obtain ⟨extra, rfl⟩ : ∃ extra : ℕ, dim = extra + 2 := ⟨dim - 2, by omega⟩
  simpa [show extra + 2 - 1 = extra + 1 by omega] using
    exists_no_tolerant_tverberg_partition_offset extra parts tol hParts hTol

/-- Universal tolerant Tverberg threshold lower bound (in `ℕ`): any cardinality `targetCard`
guaranteeing a `tol`-tolerant `parts`-part Tverberg partition for all `targetCard`-point subsets of
`ℝ^dim` (`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`) satisfies
`parts * (tol + dim + 1) - (dim - 2) ≤ targetCard`. -/
theorem tolerant_tverberg_threshold_lower_bound (dim parts tol targetCard : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol)
    (hAll : ∀ pts : Finset (Fin dim → ℝ),
      pts.card = targetCard → HasTolerantTverbergPartition dim parts tol pts) :
    parts * (tol + dim + 1) - (dim - 2) ≤ targetCard := by
  have hBound := card_gt_of_no_tolerant_tverberg_partition
    (exists_no_tolerant_tverberg_partition dim parts tol hDim hParts hTol) hAll
  have hMul : 3 * (tol + dim + 1) ≤ parts * (tol + dim + 1) :=
    Nat.mul_le_mul_right _ hParts
  omega

/-- Universal tolerant Tverberg threshold lower bound (in `ENat`):
`N(dim, parts, tol) ≥ parts * (tol + dim + 1) - (dim - 2)` for all `dim ≥ 2`, `parts ≥ 3`,
`tol ≥ 1`. -/
theorem tolerantTverbergThreshold_ge (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ((parts * (tol + dim + 1) - (dim - 2) : ℕ) : ENat) ≤
      tolerantTverbergThreshold dim parts tol := by
  have hGe := tolerantTverbergThreshold_ge_of_witness
    (exists_no_tolerant_tverberg_partition dim parts tol hDim hParts hTol)
  have hMul : 3 * (tol + dim + 1) ≤ parts * (tol + dim + 1) :=
    Nat.mul_le_mul_right _ hParts
  have hEq : parts * (tol + dim + 1) - (dim - 1) + 1 = parts * (tol + dim + 1) - (dim - 2) := by
    omega
  simpa only [hEq] using hGe

/-- Planar threshold lower bound: `N(2, parts, tol) ≥ parts * (tol + 3)` for all `parts ≥ 3`,
`tol ≥ 1`. -/
theorem planar_tolerantTverbergThreshold_ge (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    ((parts * (tol + 3) : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 parts tol := by
  simpa [add_assoc] using tolerantTverbergThreshold_ge 2 parts tol (by omega) hParts hTol

/-- Flagship planar bound `N(2, 3, 1) ≥ 12`. -/
theorem planar_triple_unit_tolerance_lower_bound :
    ((12 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 1 := by
  simpa using planar_tolerantTverbergThreshold_ge 3 1 (by omega) (by omega)

/-- Flagship spatial bound `N(3, 3, 1) ≥ 14`. -/
theorem spatial_triple_unit_tolerance_lower_bound :
    ((14 : ℕ) : ENat) ≤ tolerantTverbergThreshold 3 3 1 := by
  simpa using tolerantTverbergThreshold_ge 3 3 1 (by omega) (by omega) (by omega)

/-- Flagship planar 4-part bound `N(2, 4, 1) ≥ 16`. -/
theorem planar_quadruple_unit_tolerance_lower_bound :
    ((16 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 4 1 := by
  simpa using planar_tolerantTverbergThreshold_ge 4 1 (by omega) (by omega)

/-- Flagship planar double-tolerance bound `N(2, 3, 2) ≥ 15`. -/
theorem planar_triple_double_tolerance_lower_bound :
    ((15 : ℕ) : ENat) ≤ tolerantTverbergThreshold 2 3 2 := by
  simpa using planar_tolerantTverbergThreshold_ge 3 2 (by omega) (by omega)

/-- Strict improvement over Soberón's lower bound `parts * (tol + dim / 2 + 1)` for all
`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`. -/
theorem universal_bound_strictly_improves_soberon (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    parts * (tol + dim / 2 + 1) < parts * (tol + dim + 1) - (dim - 2) := by
  have hHalf : 1 ≤ dim - dim / 2 := by omega
  have hDiffEq :
      parts * (tol + dim + 1) =
        parts * (tol + dim / 2 + 1) + parts * (dim - dim / 2) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hGain : 3 * (dim - dim / 2) ≤ parts * (dim - dim / 2) :=
    Nat.mul_le_mul_right _ hParts
  have hOver : dim - 2 < 3 * (dim - dim / 2) := by omega
  have hPosTol : 0 < tol := by omega
  omega

/-- Strict improvement over Bereg–Haghpanah's planar lower bound
`parts * (tol + 2) + min tol (parts / 2)` for all `parts ≥ 3`, `tol ≥ 1`. -/
theorem planar_bound_strictly_improves_bereg_haghpanah (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    parts * (tol + 2) + min tol (parts / 2) < parts * (tol + 3) := by
  have hMin : min tol (parts / 2) ≤ parts / 2 := min_le_right _ _
  have hExpand : parts * (tol + 3) = parts * (tol + 2) + parts := by
    have hArg : tol + 3 = (tol + 2) + 1 := by omega
    rw [hArg, Nat.mul_add, Nat.mul_one]
  have hPosTol : 0 < tol := by omega
  omega

/-- Strict improvement over lifted Mulzer–Stein bounds `parts * (tol + dim + 1) - dim` for all
`dim ≥ 2`, `parts ≥ 3`, `tol ≥ 1`. -/
theorem universal_bound_strictly_improves_mulzer_stein_lifted (dim parts tol : ℕ)
    (hDim : 2 ≤ dim) (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) :
    parts * (tol + dim + 1) - dim < parts * (tol + dim + 1) - (dim - 2) := by
  have hMul : 3 * (tol + dim + 1) ≤ parts * (tol + dim + 1) :=
    Nat.mul_le_mul_right _ hParts
  omega

end TolerantTverberg
