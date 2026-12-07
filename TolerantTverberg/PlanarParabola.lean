module

public import TolerantTverberg.FarkasSeparation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Parabola Lower Bound for Tolerant Tverberg Numbers

This module proves that for all `parts ≥ 3`, `tol ≥ 1`, and `(parts, tol) ≠ (3, 1)`, there exists a
finite planar configuration of `parts * (tol + 3) - 1` distinct points admitting no `tol`-tolerant
`parts`-part Tverberg partition, certifying `N(2, parts, tol) ≥ parts * (tol + 3)`.

The base multiset places `parts * (tol + 3) - 1` points evenly across `2 * tol + 3` integer points
`(r, r^2)` on the parabola `y = x^2`. Because `parts * (tol + 3) - 1 ≤ (2 * tol + 3) * (parts - 1)`,
every vertex cluster has multiplicity at most `parts - 1`, so any color class hitting a vertex
leaves at least one other color class completely avoiding that vertex. By pigeonhole some color
class has size at most `tol + 2`; deleting `tol` of its points leaves either `∅`, a single parabola
vertex, or a cyclically adjacent edge of the convex `(2 * tol + 3)`-gon (by odd-cycle pigeonhole),
each killed by an explicit quadratic-chord Farkas certificate.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- Number of distinct parabola vertices used for tolerance `tol`. -/
def parabolaVertexCount (tol : ℕ) : ℕ := 2 * tol + 3

/-- Number of points in the planar lower-bound witness for `parts` parts and tolerance `tol`. -/
def parabolaPointCount (parts tol : ℕ) : ℕ := parts * (tol + 3) - 1

/-- Integer lattice point `(r, r^2)` on the standard parabola `y = x^2`. -/
def parabolaVertex {vertexTotal : ℕ} (vert : Fin vertexTotal) : Fin 2 → ℝ :=
  ![(vert.val : ℝ), (vert.val : ℝ) ^ 2]

/-- Balanced round-robin cluster assignment into `2 * tol + 3` parabola vertices. -/
def parabolaCluster (parts tol : ℕ) (idx : Fin (parabolaPointCount parts tol)) :
    Fin (parabolaVertexCount tol) :=
  ⟨idx.val % parabolaVertexCount tol, Nat.mod_lt _ (by dsimp [parabolaVertexCount]; omega)⟩

/-- Base indexed multiset supported on `2 * tol + 3` parabola vertices. -/
def parabolaBase (parts tol : ℕ) (idx : Fin (parabolaPointCount parts tol)) : Fin 2 → ℝ :=
  parabolaVertex (parabolaCluster parts tol idx)

theorem parabolaVertex_injective {vertexTotal : ℕ} :
    Function.Injective (parabolaVertex (vertexTotal := vertexTotal)) := by
  intro vertA vertB hEq
  have hCoord := congrFun hEq 0
  simp only [parabolaVertex, Matrix.cons_val_zero] at hCoord
  exact Fin.ext (Nat.cast_injective hCoord)

theorem parabolaPointCount_le_cluster_cap {parts tol : ℕ}
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) (hNotCorner : ¬ (parts = 3 ∧ tol = 1)) :
    parabolaPointCount parts tol ≤ parabolaVertexCount tol * (parts - 1) := by
  dsimp [parabolaPointCount, parabolaVertexCount]
  have hExcess : 2 ≤ (parts - 2) * tol := by
    by_cases hPartsMin : parts = 3
    · have hTolGe : 2 ≤ tol := by omega
      rw [hPartsMin]
      omega
    · have hMul : 2 * 1 ≤ (parts - 2) * tol := Nat.mul_le_mul (by omega) hTol
      simpa using hMul
  have hPosProd : 1 ≤ parts * (tol + 3) := by nlinarith
  zify [show 2 ≤ parts by omega, show 1 ≤ parts by omega, hPosProd] at hExcess ⊢
  nlinarith

/-- Supporting tangent functional `y - 2*pos*x + pos^2 = (x - pos)^2` at `(pos, pos^2)`. -/
def parabolaTangent (pos : ℕ) : AffineFunctional 2 :=
  ⟨![-(2 * (pos : ℝ)), 1], (pos : ℝ) ^ 2⟩

theorem eval_parabolaTangent {vertexTotal : ℕ} (pos : ℕ) (vert : Fin vertexTotal) :
    (parabolaTangent pos).eval (parabolaVertex vert) = ((vert.val : ℝ) - (pos : ℝ)) ^ 2 := by
  simp only [AffineFunctional.eval, parabolaTangent, parabolaVertex, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem eval_parabolaTangent_self {vertexTotal : ℕ} (vert : Fin vertexTotal) :
    (parabolaTangent vert.val).eval (parabolaVertex vert) = 0 := by
  rw [eval_parabolaTangent, sub_self, sq, mul_zero]

theorem eval_parabolaTangent_ne {vertexTotal : ℕ} {vertA vertB : Fin vertexTotal}
    (hNe : vertB ≠ vertA) :
    1 ≤ (parabolaTangent vertA.val).eval (parabolaVertex vertB) := by
  rw [eval_parabolaTangent]
  have hValNe : vertB.val ≠ vertA.val := fun h => hNe (Fin.ext h)
  rcases lt_or_gt_of_ne hValNe with hLt | hGt
  · have hCast : (vertB.val : ℝ) + 1 ≤ (vertA.val : ℝ) := by exact_mod_cast hLt
    nlinarith
  · have hCast : (vertA.val : ℝ) + 1 ≤ (vertB.val : ℝ) := by exact_mod_cast hGt
    nlinarith

/-- Supporting chord functional `y - (2*pos + 1)*x + pos*(pos + 1) = (x - pos)*(x - pos - 1)`
through consecutive parabola vertices `pos` and `pos + 1`. -/
def parabolaChord (pos : ℕ) : AffineFunctional 2 :=
  ⟨![-(2 * (pos : ℝ) + 1), 1], (pos : ℝ) * ((pos : ℝ) + 1)⟩

theorem eval_parabolaChord {vertexTotal : ℕ} (pos : ℕ) (vert : Fin vertexTotal) :
    (parabolaChord pos).eval (parabolaVertex vert) =
      ((vert.val : ℝ) - (pos : ℝ)) * ((vert.val : ℝ) - ((pos : ℝ) + 1)) := by
  simp only [AffineFunctional.eval, parabolaChord, parabolaVertex, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem eval_parabolaChord_off {vertexTotal : ℕ} {pos : ℕ} {vert : Fin vertexTotal}
    (hNeA : vert.val ≠ pos) (hNeB : vert.val ≠ pos + 1) :
    1 ≤ (parabolaChord pos).eval (parabolaVertex vert) := by
  rw [eval_parabolaChord]
  have hDisj : vert.val + 1 ≤ pos ∨ pos + 2 ≤ vert.val := by omega
  rcases hDisj with hLo | hHi
  · have hCast : (vert.val : ℝ) + 1 ≤ (pos : ℝ) := by exact_mod_cast hLo
    nlinarith
  · have hCast : (pos : ℝ) + 2 ≤ (vert.val : ℝ) := by exact_mod_cast hHi
    nlinarith

/-- Supporting roof chord `(vertexTotal - 1)*x - y = x * ((vertexTotal - 1) - x)` joining the
endpoints `0` and `vertexTotal - 1` of the parabola polygon. -/
def parabolaRoof (vertexTotal : ℕ) : AffineFunctional 2 :=
  ⟨![((vertexTotal - 1 : ℕ) : ℝ), -1], 0⟩

theorem eval_parabolaRoof {vertexTotal : ℕ} (vert : Fin vertexTotal) :
    (parabolaRoof vertexTotal).eval (parabolaVertex vert) =
      (vert.val : ℝ) * (((vertexTotal - 1 : ℕ) : ℝ) - (vert.val : ℝ)) := by
  simp only [AffineFunctional.eval, parabolaRoof, parabolaVertex, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem eval_parabolaRoof_off {vertexTotal : ℕ} {vert : Fin vertexTotal}
    (hPos : 0 < vert.val) (hLt : vert.val < vertexTotal - 1) :
    1 ≤ (parabolaRoof vertexTotal).eval (parabolaVertex vert) := by
  rw [eval_parabolaRoof]
  have hA : (1 : ℝ) ≤ (vert.val : ℝ) := by exact_mod_cast hPos
  have hB : (vert.val : ℝ) + 1 ≤ ((vertexTotal - 1 : ℕ) : ℝ) := by exact_mod_cast hLt
  nlinarith

/-- Odd-cycle adjacency pigeonhole: any `(tol + 2)`-element subset of `Fin (2 * tol + 3)` contains
either a consecutive pair `(pos, pos + 1)` or the wrap-around pair `(0, 2 * tol + 2)`. -/
theorem exists_adjacent_in_odd_cycle (tol : ℕ) (subset : Finset (Fin (2 * tol + 3)))
    (hCard : subset.card = tol + 2) :
    (∃ (pos : ℕ) (hPos : pos + 1 < 2 * tol + 3),
      (⟨pos, by omega⟩ : Fin (2 * tol + 3)) ∈ subset ∧ ⟨pos + 1, hPos⟩ ∈ subset) ∨
    ((⟨0, by omega⟩ : Fin (2 * tol + 3)) ∈ subset ∧
      (⟨2 * tol + 2, by omega⟩ : Fin (2 * tol + 3)) ∈ subset) := by
  by_contra hNoAdj
  push Not at hNoAdj
  rcases hNoAdj with ⟨hNoConsec, hNoWrap⟩
  let bucket : Fin (2 * tol + 3) → Fin (tol + 2) := fun vert => ⟨vert.val / 2, by omega⟩
  have hBucketInj : Set.InjOn bucket (subset : Set (Fin (2 * tol + 3))) := by
    intro vertA hA vertB hB hEq
    by_contra hNe
    have hDivEq : vertA.val / 2 = vertB.val / 2 := congrArg Fin.val hEq
    have hValNe : vertA.val ≠ vertB.val := fun h => hNe (Fin.ext h)
    rcases lt_or_gt_of_ne hValNe with hLt | hGt
    · have hSucc : vertB.val = vertA.val + 1 := by omega
      have hFinEq : (⟨vertA.val + 1, by omega⟩ : Fin (2 * tol + 3)) = vertB :=
        Fin.ext hSucc.symm
      exact hNoConsec vertA.val (by omega) (by simpa using hA) (hFinEq ▸ hB)
    · have hSucc : vertA.val = vertB.val + 1 := by omega
      have hFinEq : (⟨vertB.val + 1, by omega⟩ : Fin (2 * tol + 3)) = vertA :=
        Fin.ext hSucc.symm
      exact hNoConsec vertB.val (by omega) (by simpa using hB) (hFinEq ▸ hA)
  have hImgCard : (subset.image bucket).card = Fintype.card (Fin (tol + 2)) := by
    rw [Finset.card_image_of_injOn hBucketInj, hCard, Fintype.card_fin]
  have hImgUniv : subset.image bucket = Finset.univ :=
    Finset.eq_univ_of_card _ hImgCard
  have hBucketHit : ∀ slot : Fin (tol + 2), ∃ vert ∈ subset, bucket vert = slot := by
    intro slot
    have hIn : slot ∈ subset.image bucket := by rw [hImgUniv]; exact Finset.mem_univ slot
    exact Finset.mem_image.mp hIn
  have hTopMem : (⟨2 * tol + 2, by omega⟩ : Fin (2 * tol + 3)) ∈ subset := by
    rcases hBucketHit ⟨tol + 1, by omega⟩ with ⟨vert, hVert, hSlot⟩
    have hVal : vert.val = 2 * tol + 2 := by
      have hDiv : vert.val / 2 = tol + 1 := congrArg Fin.val hSlot
      omega
    convert hVert using 1
    exact Fin.ext hVal.symm
  have hOddMem : ∀ idx : ℕ, (hIdx : idx ≤ tol) →
      (⟨2 * idx + 1, by omega⟩ : Fin (2 * tol + 3)) ∈ subset := by
    intro idx
    induction idx with
    | zero =>
      intro _
      rcases hBucketHit ⟨0, by omega⟩ with ⟨vert, hVert, hSlot⟩
      have hDiv : vert.val / 2 = 0 := congrArg Fin.val hSlot
      have hStartNot : (⟨0, by omega⟩ : Fin (2 * tol + 3)) ∉ subset :=
        fun hIn => hNoWrap hIn hTopMem
      have hVal : vert.val = 1 := by
        by_contra hNotEq
        have hValNull : vert.val = 0 := by omega
        apply hStartNot
        convert hVert using 1
        exact Fin.ext hValNull.symm
      convert hVert using 1
      exact Fin.ext hVal.symm
    | succ pred ih =>
      intro hIdx
      have hPredMem := ih (by omega)
      rcases hBucketHit ⟨pred + 1, by omega⟩ with ⟨vert, hVert, hSlot⟩
      have hDiv : vert.val / 2 = pred + 1 := congrArg Fin.val hSlot
      have hEvenNot : (⟨2 * (pred + 1), by omega⟩ : Fin (2 * tol + 3)) ∉ subset := by
        intro hEven
        have hFinEq : (⟨2 * pred + 1 + 1, by omega⟩ : Fin (2 * tol + 3)) =
            ⟨2 * (pred + 1), by omega⟩ := Fin.ext (by simp only; omega)
        exact hNoConsec (2 * pred + 1) (by omega) hPredMem (hFinEq ▸ hEven)
      have hVal : vert.val = 2 * (pred + 1) + 1 := by
        by_contra hNotEq
        have hValEven : vert.val = 2 * (pred + 1) := by omega
        apply hEvenNot
        convert hVert using 1
        exact Fin.ext hValEven.symm
      convert hVert using 1
      exact Fin.ext hVal.symm
  have hPenultMem := hOddMem tol le_rfl
  exact hNoConsec (2 * tol + 1) (by omega) hPenultMem hTopMem

/-- Every vertex cluster on the parabola has size at most `parts - 1`, so any color class hitting
vertex `vert` leaves some other color class completely avoiding `vert`. -/
theorem parabola_cluster_avoiding_part {parts tol : ℕ}
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) (hNotCorner : ¬ (parts = 3 ∧ tol = 1))
    (color : Fin (parabolaPointCount parts tol) → Fin parts)
    (vert : Fin (parabolaVertexCount tol)) (partFocus : Fin parts)
    (hHit : ∃ idx : Fin (parabolaPointCount parts tol),
      parabolaCluster parts tol idx = vert ∧ color idx = partFocus) :
    ∃ partOther : Fin parts, partOther ≠ partFocus ∧
      ∀ idx : Fin (parabolaPointCount parts tol),
        color idx = partOther → parabolaCluster parts tol idx ≠ vert := by
  classical
  let fiber : Finset (Fin (parabolaPointCount parts tol)) :=
    Finset.univ.filter fun idx => parabolaCluster parts tol idx = vert
  have hCap := parabolaPointCount_le_cluster_cap hParts hTol hNotCorner
  let quotMap : Fin (parabolaPointCount parts tol) → Fin (parts - 1) := fun idx =>
    ⟨idx.val / parabolaVertexCount tol,
      Nat.div_lt_of_lt_mul (by linarith [idx.isLt, hCap])⟩
  have hQuotInj : Set.InjOn quotMap (fiber : Set (Fin (parabolaPointCount parts tol))) := by
    intro idxA hA idxB hB hEq
    simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    have hDivEq : idxA.val / parabolaVertexCount tol = idxB.val / parabolaVertexCount tol :=
      congrArg Fin.val hEq
    have hModEq : idxA.val % parabolaVertexCount tol = idxB.val % parabolaVertexCount tol := by
      have hAVal : idxA.val % parabolaVertexCount tol = vert.val := congrArg Fin.val hA
      have hBVal : idxB.val % parabolaVertexCount tol = vert.val := congrArg Fin.val hB
      omega
    have hReconA := Nat.div_add_mod idxA.val (parabolaVertexCount tol)
    have hReconB := Nat.div_add_mod idxB.val (parabolaVertexCount tol)
    rw [hDivEq, hModEq] at hReconA
    exact Fin.ext (hReconA.symm.trans hReconB)
  have hFiberCard : fiber.card ≤ parts - 1 := by
    calc
      fiber.card = (fiber.image quotMap).card := (Finset.card_image_of_injOn hQuotInj).symm
      _ ≤ (Finset.univ : Finset (Fin (parts - 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = parts - 1 := Finset.card_fin (parts - 1)
  have hImgLt : (fiber.image color).card < (Finset.univ : Finset (Fin parts)).card := by
    rw [Finset.card_fin]
    have hLe : (fiber.image color).card ≤ fiber.card := Finset.card_image_le
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hImgLt with ⟨partOther, _, hNotMem⟩
  refine ⟨partOther, ?_, ?_⟩
  · intro hEq
    subst hEq
    rcases hHit with ⟨idx, hClust, hCol⟩
    exact hNotMem (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hClust⟩, hCol⟩)
  · intro idx hCol hClust
    exact hNotMem (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hClust⟩, hCol⟩)

/-- The parabola multiset of size `parts * (tol + 3) - 1` is `tol`-blocked for `parts` parts. -/
theorem indexedMultisetBlocked_parabola {parts tol : ℕ}
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) (hNotCorner : ¬ (parts = 3 ∧ tol = 1)) :
    IndexedMultisetBlocked 2 parts tol (parabolaPointCount parts tol) (parabolaBase parts tol) := by
  classical
  intro color
  let partSet : Fin parts → Finset (Fin (parabolaPointCount parts tol)) := fun part =>
    Finset.univ.filter fun idx => color idx = part
  have hSumCard : ∑ part : Fin parts, (partSet part).card = parabolaPointCount parts tol := by
    have hDisj :
        (Finset.univ : Finset (Fin (parabolaPointCount parts tol))) =
          Finset.univ.biUnion partSet := by
      ext idx
      simp [partSet]
    have hPairwise :
        ∀ partA ∈ (Finset.univ : Finset (Fin parts)),
          ∀ partB ∈ (Finset.univ : Finset (Fin parts)),
            partA ≠ partB → Disjoint (partSet partA) (partSet partB) := by
      intro partA _ partB _ hNe
      rw [Finset.disjoint_left]
      intro idx hA hB
      simp only [partSet, Finset.mem_filter] at hA hB
      exact hNe (hA.right.symm.trans hB.right)
    have hCard := congrArg Finset.card hDisj
    rw [Finset.card_fin, Finset.card_biUnion hPairwise] at hCard
    exact hCard.symm
  have hExistsSmall : ∃ partFocus : Fin parts, (partSet partFocus).card ≤ tol + 2 := by
    by_contra hAllBig
    push Not at hAllBig
    have hSumGe : parts * (tol + 3) ≤ ∑ part : Fin parts, (partSet part).card := by
      calc
        parts * (tol + 3) = ∑ _part : Fin parts, (tol + 3) := by simp
        _ ≤ ∑ part : Fin parts, (partSet part).card :=
          Finset.sum_le_sum fun part _ => hAllBig part
    rw [hSumCard] at hSumGe
    dsimp [parabolaPointCount] at hSumGe
    have hPos : 1 ≤ parts * (tol + 3) := by nlinarith
    omega
  rcases hExistsSmall with ⟨partFocus, hSmall⟩
  let allVerts : Finset (Fin 2 → ℝ) :=
    (Finset.univ : Finset (Fin (parabolaVertexCount tol))).image parabolaVertex
  by_cases hTiny : (partSet partFocus).card ≤ tol
  · refine ⟨partSet partFocus, hTiny, Or.inl ⟨partFocus, ?_⟩⟩
    ext idx
    simp [partSet]
  · by_cases hSingle : (partSet partFocus).card = tol + 1
    · have hNonempty : (partSet partFocus).Nonempty := Finset.card_pos.mp (by omega)
      rcases hNonempty with ⟨keepIdx, hKeepMem⟩
      let deleted : Finset (Fin (parabolaPointCount parts tol)) :=
        (partSet partFocus).erase keepIdx
      have hDelCard : deleted.card ≤ tol := by
        rw [Finset.card_erase_of_mem hKeepMem, hSingle]
        omega
      let vert : Fin (parabolaVertexCount tol) := parabolaCluster parts tol keepIdx
      have hKeepCol : color keepIdx = partFocus := (Finset.mem_filter.mp hKeepMem).right
      rcases parabola_cluster_avoiding_part hParts hTol hNotCorner color vert partFocus
          ⟨keepIdx, rfl, hKeepCol⟩ with ⟨partOther, hNeOther, hAvoid⟩
      refine ⟨deleted, hDelCard, Or.inr ?_⟩
      refine farkas_of_vertex_face partFocus partOther hNeOther (parabolaTangent vert.val) 1
        zero_lt_one ?_ ?_
      · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
        have hEqKeep : idx = keepIdx := by
          by_contra hNeIdx
          exact hNotDel (Finset.mem_erase.mpr ⟨hNeIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩)
        subst hEqKeep
        simp only [parabolaBase, vert]
        exact le_of_eq (eval_parabolaTangent_self _)
      · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
        exact eval_parabolaTangent_ne (hAvoid idx hCol)
    · have hCardEq : (partSet partFocus).card = tol + 2 := by omega
      by_cases hClustInj :
          Set.InjOn (parabolaCluster parts tol)
            (partSet partFocus : Set (Fin (parabolaPointCount parts tol)))
      · let imgSet : Finset (Fin (parabolaVertexCount tol)) :=
          (partSet partFocus).image (parabolaCluster parts tol)
        have hImgCard : imgSet.card = tol + 2 := by
          rw [Finset.card_image_of_injOn hClustInj, hCardEq]
        have hEdge :
            ∃ (vertA vertB : Fin (parabolaVertexCount tol)) (sep : AffineFunctional 2),
              vertA ∈ imgSet ∧ vertB ∈ imgSet ∧ vertA ≠ vertB ∧
              sep.eval (parabolaVertex vertA) = 0 ∧
              sep.eval (parabolaVertex vertB) = 0 ∧
              ∀ vert : Fin (parabolaVertexCount tol),
                vert ≠ vertA → vert ≠ vertB → 1 ≤ sep.eval (parabolaVertex vert) := by
          rcases exists_adjacent_in_odd_cycle tol imgSet hImgCard with
              ⟨pos, hPos, hMemA, hMemB⟩ | ⟨hMemStart, hMemEnd⟩
          · refine ⟨⟨pos, by dsimp [parabolaVertexCount]; omega⟩, ⟨pos + 1, hPos⟩,
              parabolaChord pos, hMemA, hMemB, ?_, ?_, ?_, ?_⟩
            · intro hEq
              have hVal := congrArg Fin.val hEq
              simp only at hVal
              omega
            · rw [eval_parabolaChord]
              ring
            · rw [eval_parabolaChord]
              push_cast
              ring
            · intro vert hNeA hNeB
              exact eval_parabolaChord_off (fun h => hNeA (Fin.ext h)) (fun h => hNeB (Fin.ext h))
          · refine ⟨⟨0, by dsimp [parabolaVertexCount]; omega⟩,
              ⟨2 * tol + 2, by dsimp [parabolaVertexCount]; omega⟩,
              parabolaRoof (parabolaVertexCount tol), hMemStart, hMemEnd, ?_, ?_, ?_, ?_⟩
            · intro hEq
              have hVal := congrArg Fin.val hEq
              simp only at hVal
              omega
            · rw [eval_parabolaRoof]
              simp
            · rw [eval_parabolaRoof]
              dsimp [parabolaVertexCount]
              have hEqNat : 2 * tol + 2 = 2 * tol + 3 - 1 := by omega
              rw [hEqNat]
              ring
            · intro vert hNeA hNeB
              have hValPos : 0 < vert.val := by
                have hValNe : vert.val ≠ 0 := fun h => hNeA (Fin.ext h)
                omega
              have hValLt : vert.val < parabolaVertexCount tol - 1 := by
                have hValNe : vert.val ≠ 2 * tol + 2 := fun h => hNeB (Fin.ext h)
                have hBound := vert.isLt
                dsimp [parabolaVertexCount] at hBound ⊢
                omega
              exact eval_parabolaRoof_off hValPos hValLt
        rcases hEdge with ⟨vertA, vertB, sep, hMemA, hMemB, hVertNe, hSepA, hSepB, hSepOff⟩
        rcases Finset.mem_image.mp hMemA with ⟨keepA, hKeepAMem, hKeepAClust⟩
        rcases Finset.mem_image.mp hMemB with ⟨keepB, hKeepBMem, hKeepBClust⟩
        have hKeepNe : keepB ≠ keepA := fun hEq => hVertNe (by rw [← hKeepAClust, ← hKeepBClust, hEq])
        let deleted : Finset (Fin (parabolaPointCount parts tol)) :=
          ((partSet partFocus).erase keepA).erase keepB
        have hDelCard : deleted.card ≤ tol := by
          have hMemErase : keepB ∈ (partSet partFocus).erase keepA :=
            Finset.mem_erase.mpr ⟨hKeepNe, hKeepBMem⟩
          rw [Finset.card_erase_of_mem hMemErase, Finset.card_erase_of_mem hKeepAMem, hCardEq]
          omega
        have hColA : color keepA = partFocus := (Finset.mem_filter.mp hKeepAMem).right
        have hColB : color keepB = partFocus := (Finset.mem_filter.mp hKeepBMem).right
        rcases parabola_cluster_avoiding_part hParts hTol hNotCorner color vertA partFocus
            ⟨keepA, hKeepAClust, hColA⟩ with ⟨partAvoidA, hNeAvoidA, hAvoidA⟩
        rcases parabola_cluster_avoiding_part hParts hTol hNotCorner color vertB partFocus
            ⟨keepB, hKeepBClust, hColB⟩ with ⟨partAvoidB, hNeAvoidB, hAvoidB⟩
        refine ⟨deleted, hDelCard, Or.inr ?_⟩
        refine farkas_of_edge_face allVerts partFocus partAvoidA partAvoidB hNeAvoidA hNeAvoidB
          (parabolaVertex vertA) (parabolaVertex vertB)
          (fun hEq => hVertNe (parabolaVertex_injective hEq))
          sep 1 zero_lt_one ?_ hSepA hSepB ?_ ?_
        · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
          have hEqPair : idx = keepA ∨ idx = keepB := by
            by_contra hNeither
            push Not at hNeither
            apply hNotDel
            exact Finset.mem_erase.mpr ⟨hNeither.right,
              Finset.mem_erase.mpr ⟨hNeither.left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩⟩
          rcases hEqPair with rfl | rfl
          · exact Or.inl (by simp [parabolaBase, hKeepAClust])
          · exact Or.inr (by simp [parabolaBase, hKeepBClust])
        · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
          refine ⟨Finset.mem_image.mpr ⟨parabolaCluster parts tol idx, Finset.mem_univ _, rfl⟩, ?_⟩
          have hNeVertA := hAvoidA idx hCol
          by_cases hIsB : parabolaCluster parts tol idx = vertB
          · exact Or.inl (by simp [parabolaBase, hIsB])
          · exact Or.inr (hSepOff _ hNeVertA hIsB)
        · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
          refine ⟨Finset.mem_image.mpr ⟨parabolaCluster parts tol idx, Finset.mem_univ _, rfl⟩, ?_⟩
          have hNeVertB := hAvoidB idx hCol
          by_cases hIsA : parabolaCluster parts tol idx = vertA
          · exact Or.inl (by simp [parabolaBase, hIsA])
          · exact Or.inr (hSepOff _ hIsA hNeVertB)
      · unfold Set.InjOn at hClustInj
        push Not at hClustInj
        rcases hClustInj with ⟨keepA, hKeepAMem, keepB, hKeepBMem, hSameClust, hKeepNe⟩
        have hKeepAMem' : keepA ∈ partSet partFocus := hKeepAMem
        have hKeepBMem' : keepB ∈ partSet partFocus := hKeepBMem
        let deleted : Finset (Fin (parabolaPointCount parts tol)) :=
          ((partSet partFocus).erase keepA).erase keepB
        have hDelCard : deleted.card ≤ tol := by
          have hMemErase : keepB ∈ (partSet partFocus).erase keepA :=
            Finset.mem_erase.mpr ⟨hKeepNe.symm, hKeepBMem'⟩
          rw [Finset.card_erase_of_mem hMemErase, Finset.card_erase_of_mem hKeepAMem', hCardEq]
          omega
        let vert : Fin (parabolaVertexCount tol) := parabolaCluster parts tol keepA
        have hColA : color keepA = partFocus := (Finset.mem_filter.mp hKeepAMem').right
        rcases parabola_cluster_avoiding_part hParts hTol hNotCorner color vert partFocus
            ⟨keepA, rfl, hColA⟩ with ⟨partOther, hNeOther, hAvoid⟩
        refine ⟨deleted, hDelCard, Or.inr ?_⟩
        refine farkas_of_vertex_face partFocus partOther hNeOther (parabolaTangent vert.val) 1
          zero_lt_one ?_ ?_
        · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
          have hEqPair : idx = keepA ∨ idx = keepB := by
            by_contra hNeither
            push Not at hNeither
            apply hNotDel
            exact Finset.mem_erase.mpr ⟨hNeither.right,
              Finset.mem_erase.mpr ⟨hNeither.left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩⟩
          rcases hEqPair with rfl | rfl
          · exact le_of_eq (eval_parabolaTangent_self _)
          · simp only [parabolaBase, ← hSameClust, vert]
            exact le_of_eq (eval_parabolaTangent_self _)
        · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
          exact eval_parabolaTangent_ne (hAvoid idx hCol)

/-- Planar lower-bound witness for every `(parts, tol)` with `parts ≥ 3`, `tol ≥ 1`, and
`(parts, tol) ≠ (3, 1)`: there exists a `Finset` of `parts * (tol + 3) - 1` distinct points in
`ℝ^2` with no `tol`-tolerant `parts`-part Tverberg partition. -/
theorem exists_planar_parabola_witness (parts tol : ℕ)
    (hParts : 3 ≤ parts) (hTol : 1 ≤ tol) (hNotCorner : ¬ (parts = 3 ∧ tol = 1)) :
    ∃ pts : Finset (Fin 2 → ℝ),
      pts.card = parts * (tol + 3) - 1 ∧ ¬ HasTolerantTverbergPartition 2 parts tol pts :=
  exists_finset_witness_of_indexed_blocked (by omega) (parabolaBase parts tol)
    (indexedMultisetBlocked_parabola hParts hTol hNotCorner)

end TolerantTverberg
