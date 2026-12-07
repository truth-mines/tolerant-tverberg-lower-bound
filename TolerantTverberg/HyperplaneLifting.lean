module

public import TolerantTverberg.Defs
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Hyperplane-and-Apex Lifting for Tolerant Tverberg Lower Bounds

This module proves the dimension-lifting step for tolerant Tverberg counterexamples: given any
`count`-point finite set `ptsBase ⊆ ℝ^dim` admitting no `tol`-tolerant `parts`-part Tverberg
partition (`1 ≤ parts`), embedding `ptsBase` into the hyperplane `x_top = 0` of `ℝ^(dim + 1)` and
adjoining `parts - 1` strictly positive apex points `(0, ..., 0, height + 1)` yields a
`(count + (parts - 1))`-point finite set in `ℝ^(dim + 1)` admitting no `tol`-tolerant `parts`-part
Tverberg partition.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- Embed a point of `ℝ^dim` into the zero-height hyperplane of `ℝ^(dim + 1)`. -/
def liftBasePoint {dim : ℕ} (pt : Fin dim → ℝ) : Fin (dim + 1) → ℝ :=
  Fin.snoc pt 0

/-- An apex point on the positive lifting axis in `ℝ^(dim + 1)` at height `height + 1`. -/
def liftApexPoint {dim : ℕ} (height : ℕ) : Fin (dim + 1) → ℝ :=
  Fin.snoc 0 ((height : ℝ) + 1)

theorem liftBasePoint_injective {dim : ℕ} :
    Function.Injective (liftBasePoint (dim := dim)) := by
  intro ptA ptB hEq
  have hInit := congrArg Fin.init hEq
  simpa [liftBasePoint] using hInit

theorem liftApexPoint_injective {dim : ℕ} :
    Function.Injective (liftApexPoint (dim := dim)) := by
  intro heightA heightB hEq
  have hTop := congrFun hEq (Fin.last dim)
  simp only [liftApexPoint, Fin.snoc_last] at hTop
  have hCast : (heightA : ℝ) = (heightB : ℝ) := by linarith
  exact Nat.cast_injective hCast

theorem liftBasePoint_top {dim : ℕ} (pt : Fin dim → ℝ) :
    liftBasePoint pt (Fin.last dim) = 0 := by
  simp [liftBasePoint]

theorem liftApexPoint_top {dim : ℕ} (height : ℕ) :
    liftApexPoint (dim := dim) height (Fin.last dim) = (height : ℝ) + 1 := by
  simp [liftApexPoint]

theorem liftBasePoint_ne_liftApexPoint {dim : ℕ} (pt : Fin dim → ℝ) (height : ℕ) :
    liftBasePoint pt ≠ liftApexPoint height := by
  intro hEq
  have hTop := congrFun hEq (Fin.last dim)
  rw [liftBasePoint_top, liftApexPoint_top] at hTop
  have hNonneg : (0 : ℝ) ≤ (height : ℝ) := Nat.cast_nonneg height
  linarith

/-- Hyperplane-and-apex lifting: a `count`-point counterexample in `ℝ^dim` lifts to a
`(count + (parts - 1))`-point counterexample in `ℝ^(dim + 1)`. -/
theorem exists_lifted_witness {dim parts tol count : ℕ} (hParts : 1 ≤ parts)
    (hBase : ∃ ptsBase : Finset (Fin dim → ℝ),
      ptsBase.card = count ∧ ¬ HasTolerantTverbergPartition dim parts tol ptsBase) :
    ∃ ptsLifted : Finset (Fin (dim + 1) → ℝ),
      ptsLifted.card = count + (parts - 1) ∧
      ¬ HasTolerantTverbergPartition (dim + 1) parts tol ptsLifted := by
  classical
  rcases hBase with ⟨ptsBase, hBaseCard, hNoBase⟩
  let baseEmbed : Finset (Fin (dim + 1) → ℝ) := ptsBase.image liftBasePoint
  let apexSet : Finset (Fin (dim + 1) → ℝ) :=
    (Finset.univ : Finset (Fin (parts - 1))).image fun idx => liftApexPoint idx.val
  let ptsLifted : Finset (Fin (dim + 1) → ℝ) := baseEmbed ∪ apexSet
  have hDisj : Disjoint baseEmbed apexSet := by
    rw [Finset.disjoint_left]
    intro pt hInBase hInApex
    rcases Finset.mem_image.mp hInBase with ⟨basePt, _, rfl⟩
    rcases Finset.mem_image.mp hInApex with ⟨idx, _, hEq⟩
    exact liftBasePoint_ne_liftApexPoint basePt idx.val hEq.symm
  have hApexInj : Function.Injective (fun idx : Fin (parts - 1) => liftApexPoint (dim := dim) idx.val) := by
    intro idxA idxB hEq
    exact Fin.ext (liftApexPoint_injective hEq)
  have hBaseEmbedCard : baseEmbed.card = count := by
    rw [Finset.card_image_of_injective _ liftBasePoint_injective, hBaseCard]
  have hApexCard : apexSet.card = parts - 1 := by
    rw [Finset.card_image_of_injective _ hApexInj, Finset.card_fin]
  refine ⟨ptsLifted, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hDisj, hBaseEmbedCard, hApexCard]
  · rintro ⟨color, hColor⟩
    have hApexImgLt : (apexSet.image color).card < (Finset.univ : Finset (Fin parts)).card := by
      rw [Finset.card_fin]
      have hLe : (apexSet.image color).card ≤ apexSet.card := Finset.card_image_le
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hApexImgLt with ⟨emptyApexPart, _, hNoApex⟩
    let baseColor : (Fin dim → ℝ) → Fin parts := fun pt => color (liftBasePoint pt)
    have hExistsDel :
        ∃ deletedBase : Finset (Fin dim → ℝ),
          deletedBase ⊆ ptsBase ∧ deletedBase.card ≤ tol ∧
          ¬ (⋂ part : Fin parts,
              convexHull ℝ
                ((ptsBase.filter fun pt => pt ∉ deletedBase ∧ baseColor pt = part :
                  Finset (Fin dim → ℝ)) : Set (Fin dim → ℝ))).Nonempty := by
      by_contra hAll
      push Not at hAll
      exact hNoBase ⟨baseColor, hAll⟩
    rcases hExistsDel with ⟨deletedBase, hDelSub, hDelCard, hEmptyBase⟩
    let deletedLifted : Finset (Fin (dim + 1) → ℝ) := deletedBase.image liftBasePoint
    have hDelLiftedSub : deletedLifted ⊆ ptsLifted :=
      (Finset.image_subset_image hDelSub).trans Finset.subset_union_left
    have hDelLiftedCard : deletedLifted.card ≤ tol := Finset.card_image_le.trans hDelCard
    rcases hColor deletedLifted hDelLiftedSub hDelLiftedCard with ⟨commonPt, hCommon⟩
    -- `emptyApexPart` lies inside `baseEmbed`, forcing `commonPt (Fin.last dim) = 0`
    have hCommonTop : commonPt (Fin.last dim) = 0 := by
      have hMemEmpty := Set.mem_iInter.mp hCommon emptyApexPart
      have hHyperplaneConvex : Convex ℝ {pt : Fin (dim + 1) → ℝ | pt (Fin.last dim) = 0} := by
        intro ptA hA ptB hB weightA weightB _ _ _
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB ⊢
        rw [hA, hB]
        ring
      have hSubHyperplane :
          ((ptsLifted.filter fun pt => pt ∉ deletedLifted ∧ color pt = emptyApexPart :
              Finset (Fin (dim + 1) → ℝ)) : Set (Fin (dim + 1) → ℝ)) ⊆
            {pt : Fin (dim + 1) → ℝ | pt (Fin.last dim) = 0} := by
        intro pt hPt
        simp only [Finset.mem_coe, Finset.mem_filter, ptsLifted, Finset.mem_union] at hPt
        rcases hPt.left with hInBase | hInApex
        · rcases Finset.mem_image.mp hInBase with ⟨basePt, _, rfl⟩
          exact liftBasePoint_top basePt
        · exact absurd (Finset.mem_image.mpr ⟨pt, hInApex, hPt.right.right⟩) hNoApex
      exact convexHull_min hSubHyperplane hHyperplaneConvex hMemEmpty
    -- For every `part`, project `commonPt` back onto `convexHull ℝ` of the base part
    apply hEmptyBase
    refine ⟨Fin.init commonPt, Set.mem_iInter.mpr fun part => ?_⟩
    let basePartSet : Set (Fin dim → ℝ) :=
      ((ptsBase.filter fun pt => pt ∉ deletedBase ∧ baseColor pt = part :
        Finset (Fin dim → ℝ)) : Set (Fin dim → ℝ))
    let shadow : Set (Fin (dim + 1) → ℝ) :=
      {pt : Fin (dim + 1) → ℝ |
        0 ≤ pt (Fin.last dim) ∧ (pt (Fin.last dim) = 0 → Fin.init pt ∈ convexHull ℝ basePartSet)}
    have hShadowConvex : Convex ℝ shadow := by
      intro ptA hA ptB hB weightA weightB hWA hWB hSum
      simp only [shadow, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB ⊢
      refine ⟨by nlinarith [hA.left, hB.left], fun hNull => ?_⟩
      have hTermA : weightA * ptA (Fin.last dim) = 0 := by nlinarith [hA.left, hB.left]
      have hTermB : weightB * ptB (Fin.last dim) = 0 := by nlinarith [hA.left, hB.left]
      have hInitLin :
          Fin.init (weightA • ptA + weightB • ptB) =
            weightA • Fin.init ptA + weightB • Fin.init ptB := by
        ext coord
        simp [Fin.init]
      rw [hInitLin]
      rcases eq_or_lt_of_le hWA with hWANull | hWAPos
      · have hWBUnit : weightB = 1 := by linarith
        have hBTop : ptB (Fin.last dim) = 0 := by rw [hWBUnit, one_mul] at hTermB; exact hTermB
        simpa [← hWANull, hWBUnit] using hB.right hBTop
      · rcases eq_or_lt_of_le hWB with hWBNull | hWBPos
        · have hWAUnit : weightA = 1 := by linarith
          have hATop : ptA (Fin.last dim) = 0 := by rw [hWAUnit, one_mul] at hTermA; exact hTermA
          simpa [← hWBNull, hWAUnit] using hA.right hATop
        · have hATop : ptA (Fin.last dim) = 0 := (mul_eq_zero.mp hTermA).resolve_left hWAPos.ne'
          have hBTop : ptB (Fin.last dim) = 0 := (mul_eq_zero.mp hTermB).resolve_left hWBPos.ne'
          exact convex_convexHull ℝ basePartSet (hA.right hATop) (hB.right hBTop) hWA hWB hSum
    have hSubShadow :
        ((ptsLifted.filter fun pt => pt ∉ deletedLifted ∧ color pt = part :
            Finset (Fin (dim + 1) → ℝ)) : Set (Fin (dim + 1) → ℝ)) ⊆ shadow := by
      intro pt hPt
      simp only [Finset.mem_coe, Finset.mem_filter, ptsLifted, Finset.mem_union] at hPt
      rcases hPt.left with hInBase | hInApex
      · rcases Finset.mem_image.mp hInBase with ⟨basePt, hBaseMem, rfl⟩
        refine ⟨le_of_eq (liftBasePoint_top basePt).symm, fun _ => ?_⟩
        have hNotDelBase : basePt ∉ deletedBase := fun hDel =>
          hPt.right.left (Finset.mem_image.mpr ⟨basePt, hDel, rfl⟩)
        have hInBasePart : basePt ∈ basePartSet := by
          simp only [basePartSet, Finset.mem_coe, Finset.mem_filter]
          exact ⟨hBaseMem, hNotDelBase, hPt.right.right⟩
        simpa [liftBasePoint] using subset_convexHull ℝ basePartSet hInBasePart
      · rcases Finset.mem_image.mp hInApex with ⟨idx, _, rfl⟩
        have hPos : 0 < liftApexPoint (dim := dim) idx.val (Fin.last dim) := by
          rw [liftApexPoint_top]
          have hNonneg : (0 : ℝ) ≤ (idx.val : ℝ) := Nat.cast_nonneg idx.val
          linarith
        exact ⟨hPos.le, fun hEq => absurd hEq hPos.ne'⟩
    have hMemShadow : commonPt ∈ shadow :=
      convexHull_min hSubShadow hShadowConvex (Set.mem_iInter.mp hCommon part)
    exact hMemShadow.right hCommonTop

end TolerantTverberg
