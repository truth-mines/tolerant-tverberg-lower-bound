module

public import TolerantTverberg.FarkasSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Pentagon Lower Bound (`N(2, 3, 1) ≥ 12`)

This module proves conceptually—with zero case-enumeration brute force over colorings—that there
exists an 11-point finite subset of `ℝ^2` admitting no 1-tolerant 3-part Tverberg partition,
establishing `N(2, 3, 1) ≥ 12`.

The base 11-point multiset places 2 copies at each vertex of the regular pentagon `C_5` on the unit
circle together with 1 copy at the origin. Every 3-coloring admits a single-point deletion yielding
either an empty color class, a single-vertex or adjacent-edge supporting face of the pentagon, or
a rotated copy of one explicit chord-triple Farkas certificate.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- Central angle `2π * vert / 5` of vertex `vert ∈ ZMod 5` on the regular pentagon. -/
noncomputable def pentagonAngle (vert : ZMod 5) : ℝ :=
  2 * Real.pi * (vert.val : ℝ) / 5

/-- Vertex `vert ∈ ZMod 5` of the unit regular pentagon. -/
noncomputable def pentagonVertex (vert : ZMod 5) : Fin 2 → ℝ :=
  ![Real.cos (pentagonAngle vert), Real.sin (pentagonAngle vert)]

/-- The center point `(0, 0)` of the regular pentagon. -/
def pentagonOrigin : Fin 2 → ℝ := ![0, 0]

/-- The unique index in `Fin 11` mapped to `pentagonOrigin`. -/
def pentagonCenterIdx : Fin 11 := ⟨10, by omega⟩

/-- The pentagon vertex associated to any non-center index in `Fin 11`. -/
def pentagonVertexOf (idx : Fin 11) : ZMod 5 := ((idx.val / 2 : ℕ) : ZMod 5)

/-- The 11-point base multiset: two copies of each regular-pentagon vertex plus the origin. -/
noncomputable def pentagonBase (idx : Fin 11) : Fin 2 → ℝ :=
  if idx = pentagonCenterIdx then pentagonOrigin else pentagonVertex (pentagonVertexOf idx)

/-- Cosine of `2π / 5`. -/
noncomputable def pentagonCosShort : ℝ := Real.cos (2 * Real.pi / 5)

/-- Sine of `2π / 5`. -/
noncomputable def pentagonSinShort : ℝ := Real.sin (2 * Real.pi / 5)

/-- Cosine of `4π / 5`. -/
noncomputable def pentagonCosWide : ℝ := Real.cos (4 * Real.pi / 5)

/-- Sine of `4π / 5`. -/
noncomputable def pentagonSinWide : ℝ := Real.sin (4 * Real.pi / 5)

theorem zmod_five_exhaust (vert : ZMod 5) :
    vert = 0 ∨ vert = 1 ∨ vert = 2 ∨ vert = 3 ∨ vert = 4 := by
  rcases vert with ⟨val, hLt⟩
  match val, hLt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem fin_triple_other_parts (partA : Fin 3) :
    ∃ partB partC : Fin 3, partA ≠ partB ∧ partA ≠ partC ∧ partB ≠ partC := by
  fin_cases partA
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

theorem fin_triple_cover (partA partB partC : Fin 3)
    (hAB : partA ≠ partB) (hAC : partA ≠ partC) (hBC : partB ≠ partC) (part : Fin 3) :
    part = partA ∨ part = partB ∨ part = partC := by
  fin_cases partA <;> fin_cases partB <;> fin_cases partC <;> fin_cases part <;> simp_all

theorem fin_triple_sum {α : Type*} [CommSemiring α] (partA partB partC : Fin 3)
    (hAB : partA ≠ partB) (hAC : partA ≠ partC) (hBC : partB ≠ partC) (val : Fin 3 → α) :
    ∑ part : Fin 3, val part = val partA + val partB + val partC := by
  fin_cases partA <;> fin_cases partB <;> fin_cases partC <;>
    simp_all [Fin.sum_univ_three] <;> ring

theorem pentagonCosShort_pos : 0 < pentagonCosShort := by
  dsimp [pentagonCosShort]
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]

theorem pentagonCosShort_lt_unit : pentagonCosShort < 1 := by
  dsimp [pentagonCosShort]
  have hLt : Real.cos (2 * Real.pi / 5) < Real.cos 0 := by
    refine Real.strictAntiOn_cos ?_ ?_ (by linarith [Real.pi_pos])
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  simpa using hLt

theorem pentagonSinShort_pos : 0 < pentagonSinShort := by
  dsimp [pentagonSinShort]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> linarith [Real.pi_pos]

theorem pentagonCosWide_neg : pentagonCosWide < 0 := by
  dsimp [pentagonCosWide]
  have hLt : Real.cos (4 * Real.pi / 5) < Real.cos (Real.pi / 2) := by
    refine Real.strictAntiOn_cos ?_ ?_ (by linarith [Real.pi_pos])
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  simpa using hLt

theorem pentagonSinWide_pos : 0 < pentagonSinWide := by
  dsimp [pentagonSinWide]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> linarith [Real.pi_pos]

theorem pentagonAngle_diff_dichotomy (vertA vertB : ZMod 5) :
    pentagonAngle (vertA - vertB) = pentagonAngle vertA - pentagonAngle vertB ∨
      pentagonAngle (vertA - vertB) = pentagonAngle vertA - pentagonAngle vertB + 2 * Real.pi := by
  have hMod : ((vertA - vertB).val + vertB.val) % 5 = vertA.val := by
    have hZ : (((vertA - vertB).val + vertB.val : ℕ) : ZMod 5) = (vertA.val : ZMod 5) := by
      push_cast
      simp
    have hEq := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt vertA.val_lt] at hEq
    exact hEq
  have hA := vertA.val_lt
  have hB := vertB.val_lt
  have hD := (vertA - vertB).val_lt
  have hDisj : (vertA - vertB).val + vertB.val = vertA.val ∨
      (vertA - vertB).val + vertB.val = vertA.val + 5 := by omega
  rcases hDisj with hEq | hWrap
  · left
    have hCast : ((vertA - vertB).val : ℝ) + (vertB.val : ℝ) = (vertA.val : ℝ) := by
      exact_mod_cast hEq
    have hSub : ((vertA - vertB).val : ℝ) = (vertA.val : ℝ) - (vertB.val : ℝ) := by linarith
    dsimp [pentagonAngle]
    rw [hSub]
    ring
  · right
    have hCast : ((vertA - vertB).val : ℝ) + (vertB.val : ℝ) = (vertA.val : ℝ) + 5 := by
      exact_mod_cast hWrap
    dsimp [pentagonAngle]
    have hSub : ((vertA - vertB).val : ℝ) = (vertA.val : ℝ) - (vertB.val : ℝ) + 5 := by linarith
    rw [hSub]
    ring

theorem cos_pentagonAngle_sub (vertA vertB : ZMod 5) :
    Real.cos (pentagonAngle vertA - pentagonAngle vertB) =
      Real.cos (pentagonAngle (vertA - vertB)) := by
  rcases pentagonAngle_diff_dichotomy vertA vertB with hEq | hWrap
  · rw [hEq]
  · rw [hWrap, Real.cos_add_two_pi]

theorem sin_pentagonAngle_sub (vertA vertB : ZMod 5) :
    Real.sin (pentagonAngle vertA - pentagonAngle vertB) =
      Real.sin (pentagonAngle (vertA - vertB)) := by
  rcases pentagonAngle_diff_dichotomy vertA vertB with hEq | hWrap
  · rw [hEq]
  · rw [hWrap, Real.sin_add_two_pi]

theorem cos_pentagonAngle_eval :
    Real.cos (pentagonAngle 0) = 1 ∧
    Real.cos (pentagonAngle 1) = pentagonCosShort ∧
    Real.cos (pentagonAngle 2) = pentagonCosWide ∧
    Real.cos (pentagonAngle 3) = pentagonCosWide ∧
    Real.cos (pentagonAngle 4) = pentagonCosShort := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pentagonAngle]
  · dsimp only [pentagonAngle, pentagonCosShort]
    have hVal : (1 : ZMod 5).val = 1 := by decide
    rw [hVal]
    norm_num
  · dsimp only [pentagonAngle, pentagonCosWide]
    have hVal : (2 : ZMod 5).val = 2 := by decide
    rw [hVal]
    congr 1
    push_cast
    ring
  · dsimp only [pentagonAngle, pentagonCosWide]
    have hVal : (3 : ZMod 5).val = 3 := by decide
    rw [hVal]
    have hArg : 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
      push_cast; ring
    rw [hArg, Real.cos_two_pi_sub]
  · dsimp only [pentagonAngle, pentagonCosShort]
    have hVal : (4 : ZMod 5).val = 4 := by decide
    rw [hVal]
    have hArg : 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
      push_cast; ring
    rw [hArg, Real.cos_two_pi_sub]

theorem sin_pentagonAngle_eval :
    Real.sin (pentagonAngle 0) = 0 ∧
    Real.sin (pentagonAngle 1) = pentagonSinShort ∧
    Real.sin (pentagonAngle 2) = pentagonSinWide ∧
    Real.sin (pentagonAngle 3) = -pentagonSinWide ∧
    Real.sin (pentagonAngle 4) = -pentagonSinShort := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pentagonAngle]
  · dsimp only [pentagonAngle, pentagonSinShort]
    have hVal : (1 : ZMod 5).val = 1 := by decide
    rw [hVal]
    norm_num
  · dsimp only [pentagonAngle, pentagonSinWide]
    have hVal : (2 : ZMod 5).val = 2 := by decide
    rw [hVal]
    congr 1
    push_cast
    ring
  · dsimp only [pentagonAngle, pentagonSinWide]
    have hVal : (3 : ZMod 5).val = 3 := by decide
    rw [hVal]
    have hArg : 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
      push_cast; ring
    rw [hArg, Real.sin_two_pi_sub]
  · dsimp only [pentagonAngle, pentagonSinShort]
    have hVal : (4 : ZMod 5).val = 4 := by decide
    rw [hVal]
    have hArg : 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
      push_cast; ring
    rw [hArg, Real.sin_two_pi_sub]

/-- Supporting affine functional `1 - ⟨v_vert, x⟩` vanishing uniquely at `pentagonVertex vert`. -/
noncomputable def pentagonVertexSep (vert : ZMod 5) : AffineFunctional 2 :=
  ⟨![-Real.cos (pentagonAngle vert), -Real.sin (pentagonAngle vert)], 1⟩

theorem eval_pentagonVertexSep_vertex (vert other : ZMod 5) :
    (pentagonVertexSep vert).eval (pentagonVertex other) =
      1 - Real.cos (pentagonAngle (other - vert)) := by
  simp only [AffineFunctional.eval, pentagonVertexSep, pentagonVertex, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← cos_pentagonAngle_sub, Real.cos_sub]
  ring

theorem eval_pentagonVertexSep_self (vert : ZMod 5) :
    (pentagonVertexSep vert).eval (pentagonVertex vert) = 0 := by
  rw [eval_pentagonVertexSep_vertex, sub_self, cos_pentagonAngle_eval.left, sub_self]

theorem eval_pentagonVertexSep_origin (vert : ZMod 5) :
    (pentagonVertexSep vert).eval pentagonOrigin = 1 := by
  simp [AffineFunctional.eval, pentagonVertexSep, pentagonOrigin, Fin.sum_univ_two]

theorem eval_pentagonVertexSep_ne {vert other : ZMod 5} (hNe : other ≠ vert) :
    1 - pentagonCosShort ≤ (pentagonVertexSep vert).eval (pentagonVertex other) := by
  rw [eval_pentagonVertexSep_vertex]
  have hDiffNe : other - vert ≠ 0 := sub_ne_zero.mpr hNe
  rcases zmod_five_exhaust (other - vert) with hVal | hVal | hVal | hVal | hVal
  · exact absurd hVal hDiffNe
  · rw [hVal, cos_pentagonAngle_eval.right.left]
  · rw [hVal, cos_pentagonAngle_eval.right.right.left]
    linarith [pentagonCosShort_pos, pentagonCosWide_neg]
  · rw [hVal, cos_pentagonAngle_eval.right.right.right.left]
    linarith [pentagonCosShort_pos, pentagonCosWide_neg]
  · rw [hVal, cos_pentagonAngle_eval.right.right.right.right]

theorem pentagonVertex_injective : Function.Injective pentagonVertex := by
  intro vertA vertB hEq
  by_contra hNe
  have hGe := eval_pentagonVertexSep_ne (vert := vertA) (other := vertB) (Ne.symm hNe)
  rw [← hEq, eval_pentagonVertexSep_self] at hGe
  linarith [pentagonCosShort_lt_unit]

/-- Supporting edge functional `1 + cos(2π/5) - ⟨v_vert + v_{vert+1}, x⟩` vanishing on the
adjacent pentagon edge `{vert, vert + 1}` and at least `1` on the origin and all other vertices. -/
noncomputable def pentagonEdgeSep (vert : ZMod 5) : AffineFunctional 2 :=
  ⟨![-(Real.cos (pentagonAngle vert) + Real.cos (pentagonAngle (vert + 1))),
     -(Real.sin (pentagonAngle vert) + Real.sin (pentagonAngle (vert + 1)))],
   1 + pentagonCosShort⟩

theorem eval_pentagonEdgeSep_origin (vert : ZMod 5) :
    1 ≤ (pentagonEdgeSep vert).eval pentagonOrigin := by
  simp only [AffineFunctional.eval, pentagonEdgeSep, pentagonOrigin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
  linarith [pentagonCosShort_pos]

theorem eval_pentagonEdgeSep_vertex (vert other : ZMod 5) :
    (pentagonEdgeSep vert).eval (pentagonVertex other) =
      1 + pentagonCosShort -
        Real.cos (pentagonAngle (other - vert)) -
        Real.cos (pentagonAngle (other - (vert + 1))) := by
  simp only [AffineFunctional.eval, pentagonEdgeSep, pentagonVertex, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← cos_pentagonAngle_sub other vert, ← cos_pentagonAngle_sub other (vert + 1),
    Real.cos_sub, Real.cos_sub]
  ring

theorem eval_pentagonEdgeSep_left (vert : ZMod 5) :
    (pentagonEdgeSep vert).eval (pentagonVertex vert) = 0 := by
  rw [eval_pentagonEdgeSep_vertex]
  have hSubA : vert - vert = 0 := sub_self vert
  have hSubB : vert - (vert + 1) = 4 := by
    have hNeg : (-1 : ZMod 5) = 4 := by decide
    rw [← hNeg]
    ring
  rw [hSubA, hSubB, cos_pentagonAngle_eval.left, cos_pentagonAngle_eval.right.right.right.right]
  ring

theorem eval_pentagonEdgeSep_right (vert : ZMod 5) :
    (pentagonEdgeSep vert).eval (pentagonVertex (vert + 1)) = 0 := by
  rw [eval_pentagonEdgeSep_vertex]
  have hSubA : vert + 1 - vert = 1 := by ring
  have hSubB : vert + 1 - (vert + 1) = 0 := sub_self _
  rw [hSubA, hSubB, cos_pentagonAngle_eval.left, cos_pentagonAngle_eval.right.left]
  ring

theorem eval_pentagonEdgeSep_off {vert other : ZMod 5}
    (hNeA : other ≠ vert) (hNeB : other ≠ vert + 1) :
    1 ≤ (pentagonEdgeSep vert).eval (pentagonVertex other) := by
  rw [eval_pentagonEdgeSep_vertex]
  have hDiffNeA : other - vert ≠ 0 := sub_ne_zero.mpr hNeA
  have hDiffNeB : other - vert ≠ 1 := by
    intro hEq
    apply hNeB
    calc
      other = (other - vert) + vert := by ring
      _ = 1 + vert := by rw [hEq]
      _ = vert + 1 := by ring
  have hShift : other - (vert + 1) = (other - vert) - 1 := by ring
  rw [hShift]
  rcases zmod_five_exhaust (other - vert) with hVal | hVal | hVal | hVal | hVal
  · exact absurd hVal hDiffNeA
  · exact absurd hVal hDiffNeB
  · rw [hVal]
    have hSub : (2 : ZMod 5) - 1 = 1 := by decide
    rw [hSub, cos_pentagonAngle_eval.right.right.left, cos_pentagonAngle_eval.right.left]
    linarith [pentagonCosWide_neg]
  · rw [hVal]
    have hSub : (3 : ZMod 5) - 1 = 2 := by decide
    rw [hSub, cos_pentagonAngle_eval.right.right.right.left, cos_pentagonAngle_eval.right.right.left]
    linarith [pentagonCosShort_pos, pentagonCosWide_neg]
  · rw [hVal]
    have hSub : (4 : ZMod 5) - 1 = 3 := by decide
    rw [hSub, cos_pentagonAngle_eval.right.right.right.right,
      cos_pentagonAngle_eval.right.right.right.left]
    linarith [pentagonCosWide_neg]

/-- Rotation matrix by `-pentagonAngle rot`, mapping `pentagonVertex vert ↦ pentagonVertex (vert - rot)`
and fixing `pentagonOrigin`. -/
noncomputable def pentagonRotMatrix (rot : ZMod 5) : Fin 2 → Fin 2 → ℝ :=
  ![![Real.cos (pentagonAngle rot), Real.sin (pentagonAngle rot)],
    ![-Real.sin (pentagonAngle rot), Real.cos (pentagonAngle rot)]]

theorem applyMatrix_pentagonRot_origin (rot : ZMod 5) :
    applyMatrix (pentagonRotMatrix rot) pentagonOrigin = pentagonOrigin := by
  ext coord
  fin_cases coord <;> simp [applyMatrix, pentagonRotMatrix, pentagonOrigin, Fin.sum_univ_two]

theorem applyMatrix_pentagonRot_vertex (rot vert : ZMod 5) :
    applyMatrix (pentagonRotMatrix rot) (pentagonVertex vert) = pentagonVertex (vert - rot) := by
  ext coord
  fin_cases coord
  · change applyMatrix (pentagonRotMatrix rot) (pentagonVertex vert) 0 =
        pentagonVertex (vert - rot) 0
    simp only [applyMatrix, pentagonRotMatrix, pentagonVertex, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← cos_pentagonAngle_sub vert rot, Real.cos_sub]
    ring
  · change applyMatrix (pentagonRotMatrix rot) (pentagonVertex vert) 1 =
        pentagonVertex (vert - rot) 1
    simp only [applyMatrix, pentagonRotMatrix, pentagonVertex, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← sin_pentagonAngle_sub vert rot, Real.sin_sub]
    ring

/-- The canonical chord-triple Farkas certificate in unrotated position: separates
`famA ⊆ {v(0), v(2), origin}`, `famB ⊆ {v(0), v(3), v(4)}`, and `famC ⊆ {v(1), v(2), v(3), v(4)}`. -/
theorem farkas_pentagon_chord_canonical
    {families : Fin 3 → Set (Fin 2 → ℝ)}
    (partA partB partC : Fin 3)
    (hNeAB : partA ≠ partB) (hNeAC : partA ≠ partC) (hNeBC : partB ≠ partC)
    (hFamA : ∀ pt ∈ families partA,
      pt = pentagonOrigin ∨ pt = pentagonVertex 0 ∨ pt = pentagonVertex 2)
    (hFamB : ∀ pt ∈ families partB,
      pt = pentagonVertex 0 ∨ pt = pentagonVertex 3 ∨ pt = pentagonVertex 4)
    (hFamC : ∀ pt ∈ families partC,
      pt = pentagonVertex 1 ∨ pt = pentagonVertex 2 ∨
      pt = pentagonVertex 3 ∨ pt = pentagonVertex 4) :
    FarkasSeparation 2 3 families := by
  classical
  let fnA : AffineFunctional 2 := ⟨![0, 1 - pentagonCosWide], 0⟩
  let fnB : AffineFunctional 2 := ⟨![pentagonSinWide, -(1 - pentagonCosWide)], -pentagonSinWide⟩
  let fnC : AffineFunctional 2 := ⟨![-pentagonSinWide, 0], pentagonSinWide⟩
  let gapC : ℝ := pentagonSinWide * (1 - pentagonCosShort)
  have hGapPos : 0 < gapC :=
    mul_pos pentagonSinWide_pos (sub_pos.mpr pentagonCosShort_lt_unit)
  let fn : Fin 3 → AffineFunctional 2 := fun part =>
    if part = partA then fnA else if part = partB then fnB else fnC
  let lower : Fin 3 → ℝ := fun part =>
    if part = partC then gapC else 0
  have hCover : ∀ part : Fin 3, part = partA ∨ part = partB ∨ part = partC := by
    intro part
    fin_cases partA <;> fin_cases partB <;> fin_cases partC <;> fin_cases part <;> simp_all
  have hSumTriple : ∀ val : Fin 3 → ℝ,
      ∑ part : Fin 3, val part = val partA + val partB + val partC := by
    intro val
    fin_cases partA <;> fin_cases partB <;> fin_cases partC <;>
      simp_all [Fin.sum_univ_three] <;> ring
  refine ⟨fn, lower, ?_, ?_, ?_, ?_⟩
  · intro coord
    rw [hSumTriple]
    simp only [fn, ↓reduceIte, hNeAB.symm, hNeAC.symm, hNeBC.symm]
    fin_cases coord <;> simp [fnA, fnB, fnC]
  · rw [hSumTriple]
    simp only [fn, ↓reduceIte, hNeAB.symm, hNeAC.symm, hNeBC.symm, fnA, fnB, fnC]
    ring
  · rw [hSumTriple]
    simp only [lower, ↓reduceIte, hNeAC, hNeBC]
    linarith [hGapPos]
  · intro part pt hPt
    rcases hCover part with rfl | rfl | rfl
    · simp only [fn, lower, ↓reduceIte, hNeAC]
      rcases hFamA pt hPt with rfl | rfl | rfl
      · simp [AffineFunctional.eval, fnA, pentagonOrigin, Fin.sum_univ_two]
      · simp only [AffineFunctional.eval, fnA, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, sin_pentagonAngle_eval.left]
        ring_nf
        exact le_rfl
      · simp only [AffineFunctional.eval, fnA, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          sin_pentagonAngle_eval.right.right.left]
        nlinarith [pentagonCosWide_neg, pentagonSinWide_pos]
    · simp only [fn, lower, ↓reduceIte, hNeAB.symm, hNeBC]
      rcases hFamB pt hPt with rfl | rfl | rfl
      · simp only [AffineFunctional.eval, fnB, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.left, sin_pentagonAngle_eval.left]
        linarith
      · simp only [AffineFunctional.eval, fnB, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.right.right.left,
          sin_pentagonAngle_eval.right.right.right.left]
        linarith
      · simp only [AffineFunctional.eval, fnB, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.right.right.right,
          sin_pentagonAngle_eval.right.right.right.right]
        have hSinDiff :
            pentagonSinWide * pentagonCosShort - pentagonCosWide * pentagonSinShort =
              pentagonSinShort := by
          dsimp [pentagonSinWide, pentagonCosShort, pentagonCosWide, pentagonSinShort]
          rw [← Real.sin_sub]
          congr 1
          ring
        have hSinDouble : pentagonSinWide = 2 * pentagonSinShort * pentagonCosShort := by
          dsimp [pentagonSinWide, pentagonSinShort, pentagonCosShort]
          have hArg : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
          rw [hArg, Real.sin_two_mul]
        have hVal :
            pentagonSinWide * pentagonCosShort + -(1 - pentagonCosWide) * -pentagonSinShort +
                -pentagonSinWide =
              2 * pentagonSinShort * (1 - pentagonCosShort) := by
          linarith
        rw [hVal]
        nlinarith [pentagonSinShort_pos, pentagonCosShort_lt_unit]
    · simp only [fn, lower, ↓reduceIte, hNeAC.symm, hNeBC.symm]
      rcases hFamC pt hPt with rfl | rfl | rfl | rfl
      · simp only [AffineFunctional.eval, fnC, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.left, gapC]
        linarith
      · simp only [AffineFunctional.eval, fnC, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.right.left, gapC]
        nlinarith [pentagonSinWide_pos, pentagonCosShort_pos, pentagonCosWide_neg]
      · simp only [AffineFunctional.eval, fnC, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.right.right.left, gapC]
        nlinarith [pentagonSinWide_pos, pentagonCosShort_pos, pentagonCosWide_neg]
      · simp only [AffineFunctional.eval, fnC, pentagonVertex, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          cos_pentagonAngle_eval.right.right.right.right, gapC]
        linarith

/-- Rotated chord-triple Farkas certificate for any cyclic shift `rot ∈ ZMod 5`. -/
theorem farkas_pentagon_chord_rotated (rot : ZMod 5)
    {families : Fin 3 → Set (Fin 2 → ℝ)}
    (partA partB partC : Fin 3)
    (hNeAB : partA ≠ partB) (hNeAC : partA ≠ partC) (hNeBC : partB ≠ partC)
    (hFamA : ∀ pt ∈ families partA,
      pt = pentagonOrigin ∨ pt = pentagonVertex rot ∨ pt = pentagonVertex (rot + 2))
    (hFamB : ∀ pt ∈ families partB,
      pt = pentagonVertex rot ∨ pt = pentagonVertex (rot + 3) ∨ pt = pentagonVertex (rot + 4))
    (hFamC : ∀ pt ∈ families partC,
      pt = pentagonVertex (rot + 1) ∨ pt = pentagonVertex (rot + 2) ∨
      pt = pentagonVertex (rot + 3) ∨ pt = pentagonVertex (rot + 4)) :
    FarkasSeparation 2 3 families := by
  refine farkas_of_pullbackMatrix (pentagonRotMatrix rot) ?_
  refine farkas_pentagon_chord_canonical partA partB partC hNeAB hNeAC hNeBC ?_ ?_ ?_
  · rintro _ ⟨pt, hPt, rfl⟩
    rcases hFamA pt hPt with rfl | rfl | rfl
    · exact Or.inl (applyMatrix_pentagonRot_origin rot)
    · refine Or.inr (Or.inl ?_)
      rw [applyMatrix_pentagonRot_vertex, sub_self]
    · refine Or.inr (Or.inr ?_)
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
  · rintro _ ⟨pt, hPt, rfl⟩
    rcases hFamB pt hPt with rfl | rfl | rfl
    · refine Or.inl ?_
      rw [applyMatrix_pentagonRot_vertex, sub_self]
    · refine Or.inr (Or.inl ?_)
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
    · refine Or.inr (Or.inr ?_)
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
  · rintro _ ⟨pt, hPt, rfl⟩
    rcases hFamC pt hPt with rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
    · refine Or.inr (Or.inl ?_)
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [applyMatrix_pentagonRot_vertex]
      congr 1
      ring

/-- Every pentagon vertex has exactly two copies in `Fin 11`, so any color class hitting `vert`
leaves another color class completely avoiding `vert`. -/
theorem pentagon_avoiding_part (color : Fin 11 → Fin 3)
    (vert : ZMod 5) (partFocus : Fin 3)
    (hHit : ∃ idx : Fin 11,
      idx ≠ pentagonCenterIdx ∧ pentagonVertexOf idx = vert ∧ color idx = partFocus) :
    ∃ partOther : Fin 3, partOther ≠ partFocus ∧
      ∀ idx : Fin 11, color idx = partOther →
        idx = pentagonCenterIdx ∨ pentagonVertexOf idx ≠ vert := by
  classical
  let fiber : Finset (Fin 11) :=
    Finset.univ.filter fun idx => idx ≠ pentagonCenterIdx ∧ pentagonVertexOf idx = vert
  have hFiberSub : fiber ⊆ {⟨2 * vert.val, by have := vert.val_lt; omega⟩,
      ⟨2 * vert.val + 1, by have := vert.val_lt; omega⟩} := by
    intro idx hIdx
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hIdx
    have hLtTen : idx.val < 10 := by
      have hNeTen : idx.val ≠ 10 := fun h => hIdx.left (Fin.ext h)
      have := idx.isLt
      omega
    have hDivLt : idx.val / 2 < 5 := by omega
    have hDivEq : idx.val / 2 = vert.val := by
      have hCast := congrArg ZMod.val hIdx.right
      simpa [pentagonVertexOf, ZMod.val_natCast, Nat.mod_eq_of_lt hDivLt] using hCast
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hSplit : idx.val = 2 * vert.val ∨ idx.val = 2 * vert.val + 1 := by omega
    rcases hSplit with hEven | hOdd
    · exact Or.inl (Fin.ext hEven)
    · exact Or.inr (Fin.ext hOdd)
  have hFiberCard : fiber.card ≤ 2 :=
    (Finset.card_le_card hFiberSub).trans Finset.card_le_two
  have hImgLt : (fiber.image color).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  rcases Finset.exists_mem_notMem_of_card_lt_card hImgLt with ⟨partOther, _, hNotMem⟩
  refine ⟨partOther, ?_, ?_⟩
  · intro hEq
    subst hEq
    rcases hHit with ⟨idx, hNe, hVert, hCol⟩
    exact hNotMem (Finset.mem_image.mpr
      ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNe, hVert⟩, hCol⟩)
  · intro idx hCol
    by_cases hCenter : idx = pentagonCenterIdx
    · exact Or.inl hCenter
    · refine Or.inr fun hVert => hNotMem ?_
      exact Finset.mem_image.mpr
        ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCenter, hVert⟩, hCol⟩

/-- Any 3-element subset of `ZMod 5` contains a cyclically adjacent pair `(vert, vert + 1)`. -/
theorem exists_adjacent_in_zmod_five (subset : Finset (ZMod 5)) (hCard : subset.card = 3) :
    ∃ vert : ZMod 5, vert ∈ subset ∧ vert + 1 ∈ subset := by
  by_contra hNoAdj
  push Not at hNoAdj
  have hCardLe : subset.card ≤ 2 := by
    have hBound :
        ∀ (flagA flagB flagC flagD flagE : Bool),
          !(flagA && flagB) → !(flagB && flagC) → !(flagC && flagD) →
          !(flagD && flagE) → !(flagE && flagA) →
          (if flagA then 1 else 0) + (if flagB then 1 else 0) + (if flagC then 1 else 0) +
            (if flagD then 1 else 0) + (if flagE then 1 else 0) ≤ 2 := by
      decide
    have hSpec := hBound (decide ((0 : ZMod 5) ∈ subset)) (decide ((1 : ZMod 5) ∈ subset))
      (decide ((2 : ZMod 5) ∈ subset)) (decide ((3 : ZMod 5) ∈ subset))
      (decide ((4 : ZMod 5) ∈ subset))
    have hSumEq :
        subset.card =
          (if decide ((0 : ZMod 5) ∈ subset) then 1 else 0) +
          (if decide ((1 : ZMod 5) ∈ subset) then 1 else 0) +
          (if decide ((2 : ZMod 5) ∈ subset) then 1 else 0) +
          (if decide ((3 : ZMod 5) ∈ subset) then 1 else 0) +
          (if decide ((4 : ZMod 5) ∈ subset) then 1 else 0) := by
      have hCount : (Finset.univ.filter fun v : ZMod 5 => v ∈ subset).card = subset.card := by
        simp
      have hUniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      have hNotA : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
      have hNotB : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
      have hNotC : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
      have hNotD : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
      rw [← hCount, Finset.card_filter, hUniv, Finset.sum_insert hNotA, Finset.sum_insert hNotB,
        Finset.sum_insert hNotC, Finset.sum_insert hNotD, Finset.sum_singleton]
      simp only [decide_eq_true_eq]
      omega
    rw [hSumEq]
    refine hSpec ?_ ?_ ?_ ?_ ?_
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hA : (0 : ZMod 5) ∈ subset
      · exact Or.inr (by simpa using hNoAdj 0 hA)
      · exact Or.inl hA
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hA : (1 : ZMod 5) ∈ subset
      · exact Or.inr (by
          have hSucc : (1 : ZMod 5) + 1 = 2 := by decide
          simpa [hSucc] using hNoAdj 1 hA)
      · exact Or.inl hA
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hA : (2 : ZMod 5) ∈ subset
      · exact Or.inr (by
          have hSucc : (2 : ZMod 5) + 1 = 3 := by decide
          simpa [hSucc] using hNoAdj 2 hA)
      · exact Or.inl hA
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hA : (3 : ZMod 5) ∈ subset
      · exact Or.inr (by
          have hSucc : (3 : ZMod 5) + 1 = 4 := by decide
          simpa [hSucc] using hNoAdj 3 hA)
      · exact Or.inl hA
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hA : (4 : ZMod 5) ∈ subset
      · exact Or.inr (by
          have hWrap : (4 : ZMod 5) + 1 = 0 := by decide
          simpa [hWrap] using hNoAdj 4 hA)
      · exact Or.inl hA
  omega

/-- Helper: kill a coloring when some deletion of size `≤ 1` isolates a color class onto a single
pentagon vertex `vert`. -/
theorem pentagon_farkas_single_vertex (color : Fin 11 → Fin 3)
    (deleted : Finset (Fin 11)) (partFocus : Fin 3) (vert : ZMod 5)
    (hHit : ∃ idx : Fin 11,
      idx ≠ pentagonCenterIdx ∧ pentagonVertexOf idx = vert ∧ color idx = partFocus)
    (hSupport : ∀ idx : Fin 11, idx ∉ deleted → color idx = partFocus →
      idx ≠ pentagonCenterIdx ∧ pentagonVertexOf idx = vert) :
    FarkasSeparation 2 3
      (fun part => pentagonBase '' {idx : Fin 11 | idx ∉ deleted ∧ color idx = part}) := by
  rcases pentagon_avoiding_part color vert partFocus hHit with ⟨partOther, hNeOther, hAvoid⟩
  refine farkas_of_vertex_face partFocus partOther hNeOther (pentagonVertexSep vert)
    (1 - pentagonCosShort) (sub_pos.mpr pentagonCosShort_lt_unit) ?_ ?_
  · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
    rcases hSupport idx hNotDel hCol with ⟨hNeCenter, hVert⟩
    simp only [pentagonBase, hNeCenter, ↓reduceIte, hVert]
    exact le_of_eq (eval_pentagonVertexSep_self vert)
  · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
    rcases hAvoid idx hCol with rfl | hVertNe
    · simp only [pentagonBase, ↓reduceIte, eval_pentagonVertexSep_origin]
      linarith [pentagonCosShort_pos]
    · by_cases hCenter : idx = pentagonCenterIdx
      · simp only [pentagonBase, hCenter, ↓reduceIte, eval_pentagonVertexSep_origin]
        linarith [pentagonCosShort_pos]
      · simp only [pentagonBase, hCenter, ↓reduceIte]
        exact eval_pentagonVertexSep_ne hVertNe

/-- Helper: kill a coloring when some deletion of size `≤ 1` isolates a color class onto an
adjacent pentagon edge `{vert, vert + 1}`, given two parts ≠ `partFocus` avoiding `vert` and
`vert + 1` respectively. -/
theorem pentagon_farkas_edge (color : Fin 11 → Fin 3)
    (deleted : Finset (Fin 11)) (partFocus partAvoidA partAvoidB : Fin 3) (vert : ZMod 5)
    (hNeA : partAvoidA ≠ partFocus) (hNeB : partAvoidB ≠ partFocus)
    (hSupport : ∀ idx : Fin 11, idx ∉ deleted → color idx = partFocus →
      idx ≠ pentagonCenterIdx ∧
        (pentagonVertexOf idx = vert ∨ pentagonVertexOf idx = vert + 1))
    (hAvoidA : ∀ idx : Fin 11, idx ∉ deleted → color idx = partAvoidA →
      idx = pentagonCenterIdx ∨ pentagonVertexOf idx ≠ vert)
    (hAvoidB : ∀ idx : Fin 11, idx ∉ deleted → color idx = partAvoidB →
      idx = pentagonCenterIdx ∨ pentagonVertexOf idx ≠ vert + 1) :
    FarkasSeparation 2 3
      (fun part => pentagonBase '' {idx : Fin 11 | idx ∉ deleted ∧ color idx = part}) := by
  classical
  let allPts : Finset (Fin 2 → ℝ) := Finset.univ.image pentagonBase
  have hVertNe : vert ≠ vert + 1 := by
    intro hEq
    have hUnit : (0 : ZMod 5) = 1 := by
      have := congrArg (fun x => x - vert) hEq
      simpa using this
    exact absurd hUnit (by decide)
  refine farkas_of_edge_face allPts partFocus partAvoidA partAvoidB hNeA hNeB
    (pentagonVertex vert) (pentagonVertex (vert + 1))
    (fun hEq => hVertNe (pentagonVertex_injective hEq))
    (pentagonEdgeSep vert) 1 zero_lt_one ?_
    (eval_pentagonEdgeSep_left vert) (eval_pentagonEdgeSep_right vert) ?_ ?_
  · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
    rcases hSupport idx hNotDel hCol with ⟨hNeCenter, hPair⟩
    simp only [pentagonBase, hNeCenter, ↓reduceIte]
    rcases hPair with hV | hV
    · exact Or.inl (congrArg pentagonVertex hV)
    · exact Or.inr (congrArg pentagonVertex hV)
  · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
    refine ⟨Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, ?_⟩
    by_cases hCenter : idx = pentagonCenterIdx
    · simp only [pentagonBase, hCenter, ↓reduceIte]
      exact Or.inr (eval_pentagonEdgeSep_origin vert)
    · simp only [pentagonBase, hCenter, ↓reduceIte]
      have hNeVert : pentagonVertexOf idx ≠ vert := by
        rcases hAvoidA idx hNotDel hCol with hC | hN
        · exact absurd hC hCenter
        · exact hN
      by_cases hIsRight : pentagonVertexOf idx = vert + 1
      · exact Or.inl (congrArg pentagonVertex hIsRight)
      · exact Or.inr (eval_pentagonEdgeSep_off hNeVert hIsRight)
  · rintro pt ⟨idx, ⟨hNotDel, hCol⟩, rfl⟩
    refine ⟨Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, ?_⟩
    by_cases hCenter : idx = pentagonCenterIdx
    · simp only [pentagonBase, hCenter, ↓reduceIte]
      exact Or.inr (eval_pentagonEdgeSep_origin vert)
    · simp only [pentagonBase, hCenter, ↓reduceIte]
      have hNeRight : pentagonVertexOf idx ≠ vert + 1 := by
        rcases hAvoidB idx hNotDel hCol with hC | hN
        · exact absurd hC hCenter
        · exact hN
      by_cases hIsLeft : pentagonVertexOf idx = vert
      · exact Or.inl (congrArg pentagonVertex hIsLeft)
      · exact Or.inr (eval_pentagonEdgeSep_off hIsLeft hNeRight)

/-- The aligned chord subcase: `centerPart` holds the origin plus one copy each of `rot` and
`rot + 2`, the other two parts `partX, partY` each have size 4, and the remaining copy `copyBase`
of `rot` belongs to `partX`. -/
theorem pentagon_blocked_aligned (color : Fin 11 → Fin 3)
    (rot : ZMod 5) (centerPart partX partY : Fin 3)
    (hNeCX : centerPart ≠ partX) (hNeCY : centerPart ≠ partY) (hNeXY : partX ≠ partY)
    (hCenterCol : color pentagonCenterIdx = centerPart)
    (hCardX : (Finset.univ.filter fun idx => color idx = partX).card = 4)
    (keepBase keepChord : Fin 11)
    (hKeepBaseNe : keepBase ≠ pentagonCenterIdx) (hKeepChordNe : keepChord ≠ pentagonCenterIdx)
    (hKeepBaseV : pentagonVertexOf keepBase = rot)
    (hKeepChordV : pentagonVertexOf keepChord = rot + 2)
    (hCenterMembers : ∀ idx : Fin 11, color idx = centerPart →
      idx = pentagonCenterIdx ∨ idx = keepBase ∨ idx = keepChord)
    (hKeepBaseCol : color keepBase = centerPart)
    (hKeepChordCol : color keepChord = centerPart)
    (copyBase : Fin 11) (hCopyBaseNe : copyBase ≠ pentagonCenterIdx)
    (hCopyBaseV : pentagonVertexOf copyBase = rot)
    (hCopyBaseDiff : copyBase ≠ keepBase)
    (hCopyBaseCol : color copyBase = partX) :
    ∃ deleted : Finset (Fin 11), deleted.card ≤ 1 ∧
      FarkasSeparation 2 3
        (fun part => pentagonBase '' {idx : Fin 11 | idx ∉ deleted ∧ color idx = part}) := by
  classical
  have hCopyUnique : ∀ (vert : ZMod 5) (idxA idxB idxC : Fin 11),
      idxA ≠ pentagonCenterIdx → idxB ≠ pentagonCenterIdx → idxC ≠ pentagonCenterIdx →
      pentagonVertexOf idxA = vert → pentagonVertexOf idxB = vert → pentagonVertexOf idxC = vert →
      idxA ≠ idxB → idxC = idxA ∨ idxC = idxB := by
    intro vert idxA idxB idxC hNA hNB hNC hVA hVB hVC hDiff
    have hValLt : ∀ idx : Fin 11, idx ≠ pentagonCenterIdx → idx.val < 10 := by
      intro idx hN
      have hNeTen : idx.val ≠ 10 := fun h => hN (Fin.ext h)
      have := idx.isLt
      omega
    have hDivEq : ∀ idx : Fin 11, idx ≠ pentagonCenterIdx → pentagonVertexOf idx = vert →
        idx.val / 2 = vert.val := by
      intro idx hN hV
      have hLt : idx.val / 2 < 5 := by have := hValLt idx hN; omega
      have hCast := congrArg ZMod.val hV
      simpa [pentagonVertexOf, ZMod.val_natCast, Nat.mod_eq_of_lt hLt] using hCast
    have hDA := hDivEq idxA hNA hVA
    have hDB := hDivEq idxB hNB hVB
    have hDC := hDivEq idxC hNC hVC
    have hValNe : idxA.val ≠ idxB.val := fun h => hDiff (Fin.ext h)
    have hDisj : idxC.val = idxA.val ∨ idxC.val = idxB.val := by omega
    rcases hDisj with hE | hE
    · exact Or.inl (Fin.ext hE)
    · exact Or.inr (Fin.ext hE)
  have hTwinCopies : ∀ vert : ZMod 5, ∃ idxA idxB : Fin 11,
      idxA ≠ pentagonCenterIdx ∧ idxB ≠ pentagonCenterIdx ∧ idxA ≠ idxB ∧
      pentagonVertexOf idxA = vert ∧ pentagonVertexOf idxB = vert := by
    intro vert
    have hV := vert.val_lt
    refine ⟨⟨2 * vert.val, by omega⟩, ⟨2 * vert.val + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq; have hV := congrArg Fin.val hEq; simp only [pentagonCenterIdx] at hV; omega
    · intro hEq; have hV := congrArg Fin.val hEq; simp only [pentagonCenterIdx] at hV; omega
    · intro hEq; have hV := congrArg Fin.val hEq; simp only at hV; omega
    · dsimp [pentagonVertexOf]
      have hDiv : 2 * vert.val / 2 = vert.val := by omega
      rw [hDiv, ZMod.natCast_zmod_val]
    · dsimp [pentagonVertexOf]
      have hDiv : (2 * vert.val + 1) / 2 = vert.val := by omega
      rw [hDiv, ZMod.natCast_zmod_val]
  have hOtherCopy : ∀ (vert : ZMod 5) (fixed : Fin 11),
      fixed ≠ pentagonCenterIdx → pentagonVertexOf fixed = vert →
      ∃ twin : Fin 11, twin ≠ pentagonCenterIdx ∧ twin ≠ fixed ∧ pentagonVertexOf twin = vert := by
    intro vert fixed hFixedNe hFixedV
    rcases hTwinCopies vert with ⟨idxA, idxB, hNA, hNB, hAB, hVA, hVB⟩
    by_cases hEq : fixed = idxA
    · exact ⟨idxB, hNB, by rw [hEq]; exact hAB.symm, hVB⟩
    · exact ⟨idxA, hNA, Ne.symm hEq, hVA⟩
  rcases hOtherCopy (rot + 2) keepChord hKeepChordNe hKeepChordV with
    ⟨copyChord, hCopyChordNe, hCopyChordDiff, hCopyChordV⟩
  rcases hTwinCopies (rot + 1) with
    ⟨copyAdjA, copyAdjB, hAdjANe, hAdjBNe, hAdjDiff, hAdjAV, hAdjBV⟩
  have hVertNeRot : ∀ (shift : ZMod 5), shift ≠ 0 → rot + shift ≠ rot := by
    intro shift hS hEq
    apply hS
    have := congrArg (fun x => x - rot) hEq
    simpa using this
  have hCenterSupport : ∀ idx : Fin 11, color idx = centerPart →
      pentagonBase idx = pentagonOrigin ∨
      pentagonBase idx = pentagonVertex rot ∨
      pentagonBase idx = pentagonVertex (rot + 2) := by
    intro idx hCol
    rcases hCenterMembers idx hCol with rfl | rfl | rfl
    · exact Or.inl (by simp [pentagonBase])
    · exact Or.inr (Or.inl (by simp [pentagonBase, hKeepBaseNe, hKeepBaseV]))
    · exact Or.inr (Or.inr (by simp [pentagonBase, hKeepChordNe, hKeepChordV]))
  have hPartYAvoidsRot : ∀ idx : Fin 11, color idx = partY →
      idx ≠ pentagonCenterIdx ∧ pentagonVertexOf idx ≠ rot := by
    intro idx hCol
    have hNeC : idx ≠ pentagonCenterIdx := fun h => hNeCY (by rw [← hCenterCol, ← h, hCol])
    refine ⟨hNeC, fun hV => ?_⟩
    rcases hCopyUnique rot keepBase copyBase idx hKeepBaseNe hCopyBaseNe hNeC
        hKeepBaseV hCopyBaseV hV hCopyBaseDiff.symm with rfl | rfl
    · exact hNeCY (hKeepBaseCol.symm.trans hCol)
    · exact hNeXY (hCopyBaseCol.symm.trans hCol)
  have hShiftEq : ∀ (x s : ZMod 5), x - rot = s → x = rot + s := by
    intro x s hEq
    calc
      x = (x - rot) + rot := by ring
      _ = s + rot := by rw [hEq]
      _ = rot + s := by ring
  have hPartYSub : ∀ idx : Fin 11, color idx = partY →
      pentagonBase idx = pentagonVertex (rot + 1) ∨
      pentagonBase idx = pentagonVertex (rot + 2) ∨
      pentagonBase idx = pentagonVertex (rot + 3) ∨
      pentagonBase idx = pentagonVertex (rot + 4) := by
    intro idx hCol
    rcases hPartYAvoidsRot idx hCol with ⟨hNeC, hNeRot⟩
    simp only [pentagonBase, hNeC, ↓reduceIte]
    have hDiffNe : pentagonVertexOf idx - rot ≠ 0 := sub_ne_zero.mpr hNeRot
    rcases zmod_five_exhaust (pentagonVertexOf idx - rot) with hD | hD | hD | hD | hD
    · exact absurd hD hDiffNe
    · exact Or.inl (congrArg pentagonVertex (hShiftEq _ _ hD))
    · exact Or.inr (Or.inl (congrArg pentagonVertex (hShiftEq _ _ hD)))
    · exact Or.inr (Or.inr (Or.inl (congrArg pentagonVertex (hShiftEq _ _ hD))))
    · exact Or.inr (Or.inr (Or.inr (congrArg pentagonVertex (hShiftEq _ _ hD))))
  have hCopyChordNotCenter : color copyChord ≠ centerPart := by
    intro hCol
    rcases hCenterMembers copyChord hCol with hEq | hEq | hEq
    · exact hCopyChordNe hEq
    · have hV : rot + 2 = rot := hCopyChordV.symm.trans (by rw [hEq, hKeepBaseV])
      exact hVertNeRot 2 (by decide) hV
    · exact hCopyChordDiff hEq
  have hCoverPart := fin_triple_cover centerPart partX partY hNeCX hNeCY hNeXY
  rcases hCoverPart (color copyChord) with hBad | hChordInX | hChordInY
  · exact absurd hBad hCopyChordNotCenter
  · -- Both `copyBase` and `copyChord` belong to `partX`
    by_cases hAdjInX : color copyAdjA = partX ∨ color copyAdjB = partX
    · -- `partY` has at most one copy of `rot + 1`; delete it to isolate `partY` on `{rot+3, rot+4}`
      let delIdx : Fin 11 := if color copyAdjA = partX then copyAdjB else copyAdjA
      refine ⟨{delIdx}, by simp, ?_⟩
      refine pentagon_farkas_edge color {delIdx} partY centerPart centerPart (rot + 3)
        hNeCY hNeCY ?_ ?_ ?_
      · intro idx hNotDel hColY
        rcases hPartYAvoidsRot idx hColY with ⟨hNeC, hNeRot⟩
        refine ⟨hNeC, ?_⟩
        have hNeChord : pentagonVertexOf idx ≠ rot + 2 := by
          intro hV
          rcases hCopyUnique (rot + 2) keepChord copyChord idx hKeepChordNe hCopyChordNe hNeC
              hKeepChordV hCopyChordV hV hCopyChordDiff.symm with rfl | rfl
          · exact hNeCY (hKeepChordCol.symm.trans hColY)
          · exact hNeXY (hChordInX.symm.trans hColY)
        have hNeAdj : pentagonVertexOf idx ≠ rot + 1 := by
          intro hV
          rcases hCopyUnique (rot + 1) copyAdjA copyAdjB idx hAdjANe hAdjBNe hNeC
              hAdjAV hAdjBV hV hAdjDiff with hEq | hEq
          · rw [hEq] at hColY hNotDel
            by_cases hA : color copyAdjA = partX
            · exact hNeXY (hA.symm.trans hColY)
            · apply hNotDel
              simp [delIdx, hA]
          · rw [hEq] at hColY hNotDel
            by_cases hA : color copyAdjA = partX
            · apply hNotDel
              simp [delIdx, hA]
            · rcases hAdjInX with hAx | hBx
              · exact absurd hAx hA
              · exact hNeXY (hBx.symm.trans hColY)
        have hDiffBase : pentagonVertexOf idx - rot ≠ 0 := sub_ne_zero.mpr hNeRot
        have hDiffAdj : pentagonVertexOf idx - rot ≠ 1 := fun h => hNeAdj (hShiftEq _ _ h)
        have hDiffChord : pentagonVertexOf idx - rot ≠ 2 := fun h => hNeChord (hShiftEq _ _ h)
        rcases zmod_five_exhaust (pentagonVertexOf idx - rot) with hD | hD | hD | hD | hD
        · exact absurd hD hDiffBase
        · exact absurd hD hDiffAdj
        · exact absurd hD hDiffChord
        · exact Or.inl (hShiftEq _ _ hD)
        · refine Or.inr ?_
          rw [hShiftEq _ _ hD]
          ring
      · intro idx _ hColC
        rcases hCenterMembers idx hColC with rfl | rfl | rfl
        · exact Or.inl rfl
        · refine Or.inr ?_
          rw [hKeepBaseV]
          exact fun h => hVertNeRot 3 (by decide) h.symm
        · refine Or.inr ?_
          rw [hKeepChordV]
          intro hEq
          have hUnit : (2 : ZMod 5) = 3 := by
            have := congrArg (fun x => x - rot) hEq
            simpa using this
          exact absurd hUnit (by decide)
      · intro idx _ hColC
        rcases hCenterMembers idx hColC with rfl | rfl | rfl
        · exact Or.inl rfl
        · refine Or.inr ?_
          rw [hKeepBaseV]
          intro hEq
          have hUnit : (0 : ZMod 5) = 3 + 1 := by
            have := congrArg (fun x => x - rot) hEq
            simpa [add_assoc] using this
          exact absurd hUnit (by decide)
        · refine Or.inr ?_
          rw [hKeepChordV]
          intro hEq
          have hUnit : (2 : ZMod 5) = 3 + 1 := by
            have := congrArg (fun x => x - rot) hEq
            simpa [add_assoc] using this
          exact absurd hUnit (by decide)
    · -- Neither copy of `rot + 1` is in `partX`; delete `copyChord` to trigger chord-triple certificate
      push Not at hAdjInX
      refine ⟨{copyChord}, by simp, ?_⟩
      refine farkas_pentagon_chord_rotated rot centerPart partX partY hNeCX hNeCY hNeXY ?_ ?_ ?_
      · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
        exact hCenterSupport idx hCol
      · rintro pt ⟨idx, ⟨hNotDel, hColX⟩, rfl⟩
        have hNeC : idx ≠ pentagonCenterIdx := fun h => hNeCX (by rw [← hCenterCol, ← h, hColX])
        simp only [pentagonBase, hNeC, ↓reduceIte]
        have hNeAdj : pentagonVertexOf idx ≠ rot + 1 := by
          intro hV
          rcases hCopyUnique (rot + 1) copyAdjA copyAdjB idx hAdjANe hAdjBNe hNeC
              hAdjAV hAdjBV hV hAdjDiff with rfl | rfl
          · exact hAdjInX.left hColX
          · exact hAdjInX.right hColX
        have hNeChord : pentagonVertexOf idx ≠ rot + 2 := by
          intro hV
          rcases hCopyUnique (rot + 2) keepChord copyChord idx hKeepChordNe hCopyChordNe hNeC
              hKeepChordV hCopyChordV hV hCopyChordDiff.symm with rfl | rfl
          · exact hNeCX (hKeepChordCol.symm.trans hColX)
          · exact hNotDel (Finset.mem_singleton_self _)
        have hDiffAdj : pentagonVertexOf idx - rot ≠ 1 := fun h => hNeAdj (hShiftEq _ _ h)
        have hDiffChord : pentagonVertexOf idx - rot ≠ 2 := fun h => hNeChord (hShiftEq _ _ h)
        rcases zmod_five_exhaust (pentagonVertexOf idx - rot) with hD | hD | hD | hD | hD
        · exact Or.inl (congrArg pentagonVertex (by simpa using hShiftEq _ _ hD))
        · exact absurd hD hDiffAdj
        · exact absurd hD hDiffChord
        · exact Or.inr (Or.inl (congrArg pentagonVertex (hShiftEq _ _ hD)))
        · exact Or.inr (Or.inr (congrArg pentagonVertex (hShiftEq _ _ hD)))
      · rintro pt ⟨idx, ⟨_, hColY⟩, rfl⟩
        exact hPartYSub idx hColY
  · -- `copyBase ∈ partX` and `copyChord ∈ partY`
    by_cases hBothAdjInX : color copyAdjA = partX ∧ color copyAdjB = partX
    · -- `partX` contains `{copyBase, copyAdjA, copyAdjB}` (3 distinct points); delete its 4th point
      let setX : Finset (Fin 11) := Finset.univ.filter fun idx => color idx = partX
      let triple : Finset (Fin 11) := {copyBase, copyAdjA, copyAdjB}
      have hBaseNeAdjA : copyBase ≠ copyAdjA := fun hEq =>
        hVertNeRot 1 (by decide) (hAdjAV.symm.trans (by rw [← hEq, hCopyBaseV]))
      have hBaseNeAdjB : copyBase ≠ copyAdjB := fun hEq =>
        hVertNeRot 1 (by decide) (hAdjBV.symm.trans (by rw [← hEq, hCopyBaseV]))
      have hTripleSub : triple ⊆ setX := by
        intro idx hIdx
        simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hIdx
        simp only [setX, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hIdx with rfl | rfl | rfl
        · exact hCopyBaseCol
        · exact hBothAdjInX.left
        · exact hBothAdjInX.right
      have hTripleCard : triple.card = 3 := by
        simp [triple, hBaseNeAdjA, hBaseNeAdjB, hAdjDiff]
      let deleted : Finset (Fin 11) := setX \ triple
      have hDelCard : deleted.card ≤ 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTripleSub, hCardX, hTripleCard]
      refine ⟨deleted, hDelCard, ?_⟩
      refine pentagon_farkas_edge color deleted partX partY centerPart rot
        hNeXY.symm hNeCX ?_ ?_ ?_
      · intro idx hNotDel hColX
        have hInTriple : idx ∈ triple := by
          by_contra hNotT
          exact hNotDel (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColX⟩, hNotT⟩)
        simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hInTriple
        rcases hInTriple with rfl | rfl | rfl
        · exact ⟨hCopyBaseNe, Or.inl hCopyBaseV⟩
        · exact ⟨hAdjANe, Or.inr hAdjAV⟩
        · exact ⟨hAdjBNe, Or.inr hAdjBV⟩
      · intro idx _ hColY
        exact Or.inr (hPartYAvoidsRot idx hColY).right
      · intro idx _ hColC
        rcases hCenterMembers idx hColC with rfl | rfl | rfl
        · exact Or.inl rfl
        · refine Or.inr ?_
          rw [hKeepBaseV]
          exact fun h => hVertNeRot 1 (by decide) h.symm
        · refine Or.inr ?_
          rw [hKeepChordV]
          intro hEq
          have hUnit : (2 : ZMod 5) = 1 := by
            have := congrArg (fun x => x - rot) hEq
            simpa using this
          exact absurd hUnit (by decide)
    · -- At most one of `copyAdjA, copyAdjB` is in `partX`; delete it to trigger chord-triple
      let delIdx : Fin 11 := if color copyAdjA = partX then copyAdjA else copyAdjB
      refine ⟨{delIdx}, by simp, ?_⟩
      refine farkas_pentagon_chord_rotated rot centerPart partX partY hNeCX hNeCY hNeXY ?_ ?_ ?_
      · rintro pt ⟨idx, ⟨_, hCol⟩, rfl⟩
        exact hCenterSupport idx hCol
      · rintro pt ⟨idx, ⟨hNotDel, hColX⟩, rfl⟩
        have hNeC : idx ≠ pentagonCenterIdx := fun h => hNeCX (by rw [← hCenterCol, ← h, hColX])
        simp only [pentagonBase, hNeC, ↓reduceIte]
        have hNeChord : pentagonVertexOf idx ≠ rot + 2 := by
          intro hV
          rcases hCopyUnique (rot + 2) keepChord copyChord idx hKeepChordNe hCopyChordNe hNeC
              hKeepChordV hCopyChordV hV hCopyChordDiff.symm with rfl | rfl
          · exact hNeCX (hKeepChordCol.symm.trans hColX)
          · exact hNeXY (hColX.symm.trans hChordInY)
        have hNeAdj : pentagonVertexOf idx ≠ rot + 1 := by
          intro hV
          rcases hCopyUnique (rot + 1) copyAdjA copyAdjB idx hAdjANe hAdjBNe hNeC
              hAdjAV hAdjBV hV hAdjDiff with rfl | rfl
          · apply hNotDel
            simp [delIdx, hColX]
          · by_cases hA : color copyAdjA = partX
            · exact hBothAdjInX ⟨hA, hColX⟩
            · apply hNotDel
              simp [delIdx, hA]
        have hDiffAdj : pentagonVertexOf idx - rot ≠ 1 := fun h => hNeAdj (hShiftEq _ _ h)
        have hDiffChord : pentagonVertexOf idx - rot ≠ 2 := fun h => hNeChord (hShiftEq _ _ h)
        rcases zmod_five_exhaust (pentagonVertexOf idx - rot) with hD | hD | hD | hD | hD
        · exact Or.inl (congrArg pentagonVertex (by simpa using hShiftEq _ _ hD))
        · exact absurd hD hDiffAdj
        · exact absurd hD hDiffChord
        · exact Or.inr (Or.inl (congrArg pentagonVertex (hShiftEq _ _ hD)))
        · exact Or.inr (Or.inr (congrArg pentagonVertex (hShiftEq _ _ hD)))
      · rintro pt ⟨idx, ⟨_, hColY⟩, rfl⟩
        exact hPartYSub idx hColY

/-- The 11-point regular-pentagon-plus-center multiset is 1-blocked for 3 parts. -/
theorem indexedMultisetBlocked_pentagon :
    IndexedMultisetBlocked 2 3 1 11 pentagonBase := by
  classical
  intro color
  let partSet : Fin 3 → Finset (Fin 11) := fun part =>
    Finset.univ.filter fun idx => color idx = part
  let centerPart : Fin 3 := color pentagonCenterIdx
  rcases fin_triple_other_parts centerPart with ⟨partX, partY, hNeCX, hNeCY, hNeXY⟩
  have hCoverPart := fin_triple_cover centerPart partX partY hNeCX hNeCY hNeXY
  have hSumCard :
      (partSet centerPart).card + (partSet partX).card + (partSet partY).card = 11 := by
    have hTotal : ∑ part : Fin 3, (partSet part).card = 11 := by
      have hDisj : (Finset.univ : Finset (Fin 11)) = Finset.univ.biUnion partSet := by
        ext idx; simp [partSet]
      have hPair :
          ∀ pA ∈ (Finset.univ : Finset (Fin 3)),
            ∀ pB ∈ (Finset.univ : Finset (Fin 3)),
              pA ≠ pB → Disjoint (partSet pA) (partSet pB) := by
        intro pA _ pB _ hNe
        rw [Finset.disjoint_left]
        intro idx hA hB
        simp only [partSet, Finset.mem_filter] at hA hB
        exact hNe (hA.right.symm.trans hB.right)
      have hCard := congrArg Finset.card hDisj
      rw [Finset.card_fin, Finset.card_biUnion hPair] at hCard
      exact hCard.symm
    have hExpand := fin_triple_sum centerPart partX partY hNeCX hNeCY hNeXY
      (fun part => (partSet part).card)
    omega
  -- Branch A: some color class has size at most 2
  by_cases hSmall : ∃ partFocus : Fin 3, (partSet partFocus).card ≤ 2
  · rcases hSmall with ⟨partFocus, hLe⟩
    by_cases hUnit : (partSet partFocus).card ≤ 1
    · refine ⟨partSet partFocus, hUnit, Or.inl ⟨partFocus, ?_⟩⟩
      ext idx
      simp [partSet]
    · have hCardEq : (partSet partFocus).card = 2 := by omega
      have hPick : ∃ delIdx keepIdx : Fin 11,
          delIdx ∈ partSet partFocus ∧ keepIdx ∈ partSet partFocus ∧
          delIdx ≠ keepIdx ∧ keepIdx ≠ pentagonCenterIdx := by
        rcases Finset.card_eq_two.mp hCardEq with ⟨idxA, idxB, hNeAB, hEqSet⟩
        by_cases hACenter : idxA = pentagonCenterIdx
        · refine ⟨idxA, idxB, ?_, ?_, hNeAB, fun h => hNeAB (hACenter.trans h.symm)⟩
          · rw [hEqSet]; simp
          · rw [hEqSet]; simp
        · refine ⟨idxB, idxA, ?_, ?_, hNeAB.symm, hACenter⟩
          · rw [hEqSet]; simp
          · rw [hEqSet]; simp
      rcases hPick with ⟨delIdx, keepIdx, hDelMem, hKeepMem, hDiffIdx, hKeepNeC⟩
      refine ⟨{delIdx}, by simp, Or.inr ?_⟩
      refine pentagon_farkas_single_vertex color {delIdx} partFocus (pentagonVertexOf keepIdx)
        ⟨keepIdx, hKeepNeC, rfl, (Finset.mem_filter.mp hKeepMem).right⟩ ?_
      intro idx hNotDel hCol
      have hEqKeep : idx = keepIdx := by
        have hInPair : idx ∈ ({delIdx, keepIdx} : Finset (Fin 11)) := by
          have hSub : ({delIdx, keepIdx} : Finset (Fin 11)) ⊆ partSet partFocus := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hDelMem
            · exact hKeepMem
          have hPairEq : ({delIdx, keepIdx} : Finset (Fin 11)) = partSet partFocus :=
            Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hDiffIdx, hCardEq])
          rw [hPairEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hInPair
        rcases hInPair with rfl | rfl
        · exact absurd (Finset.mem_singleton_self _) hNotDel
        · rfl
      subst hEqKeep
      exact ⟨hKeepNeC, rfl⟩
  -- Branch B: some non-center color class has size 3
  · push Not at hSmall
    by_cases hNonCenterTriple : ∃ partFocus : Fin 3,
        partFocus ≠ centerPart ∧ (partSet partFocus).card = 3
    · rcases hNonCenterTriple with ⟨partFocus, hNeC, hCardEq⟩
      have hNoCenter : ∀ idx ∈ partSet partFocus, idx ≠ pentagonCenterIdx := by
        intro idx hMem hEq
        subst hEq
        exact hNeC ((Finset.mem_filter.mp hMem).right.symm)
      by_cases hVertInj : Set.InjOn pentagonVertexOf (partSet partFocus : Set (Fin 11))
      · let vertImg : Finset (ZMod 5) := (partSet partFocus).image pentagonVertexOf
        have hImgCard : vertImg.card = 3 := by
          rw [Finset.card_image_of_injOn hVertInj, hCardEq]
        rcases exists_adjacent_in_zmod_five vertImg hImgCard with ⟨vert, hMemA, hMemB⟩
        rcases Finset.mem_image.mp hMemA with ⟨keepA, hKeepAMem, hKeepAV⟩
        rcases Finset.mem_image.mp hMemB with ⟨keepB, hKeepBMem, hKeepBV⟩
        have hKeepNe : keepB ≠ keepA := by
          intro hEq
          have hUnit : (0 : ZMod 5) = 1 := by
            have hV : vert = vert + 1 := hKeepAV.symm.trans (by rw [← hEq, hKeepBV])
            have := congrArg (fun x => x - vert) hV
            simpa using this
          exact absurd hUnit (by decide)
        let deleted : Finset (Fin 11) := ((partSet partFocus).erase keepA).erase keepB
        have hDelCard : deleted.card ≤ 1 := by
          have hBIn : keepB ∈ (partSet partFocus).erase keepA :=
            Finset.mem_erase.mpr ⟨hKeepNe, hKeepBMem⟩
          rw [Finset.card_erase_of_mem hBIn, Finset.card_erase_of_mem hKeepAMem, hCardEq]
        rcases pentagon_avoiding_part color vert partFocus
            ⟨keepA, hNoCenter keepA hKeepAMem, hKeepAV, (Finset.mem_filter.mp hKeepAMem).right⟩
          with ⟨partAvoidA, hNeAvoidA, hAvoidA⟩
        rcases pentagon_avoiding_part color (vert + 1) partFocus
            ⟨keepB, hNoCenter keepB hKeepBMem, hKeepBV, (Finset.mem_filter.mp hKeepBMem).right⟩
          with ⟨partAvoidB, hNeAvoidB, hAvoidB⟩
        refine ⟨deleted, hDelCard, Or.inr ?_⟩
        refine pentagon_farkas_edge color deleted partFocus partAvoidA partAvoidB vert
          hNeAvoidA hNeAvoidB ?_ (fun idx _ hCol => hAvoidA idx hCol)
          (fun idx _ hCol => hAvoidB idx hCol)
        intro idx hNotDel hCol
        have hInPair : idx = keepA ∨ idx = keepB := by
          by_contra hNeither
          push Not at hNeither
          exact hNotDel (Finset.mem_erase.mpr ⟨hNeither.right,
            Finset.mem_erase.mpr ⟨hNeither.left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩⟩)
        rcases hInPair with hEq | hEq
        · rw [hEq]
          exact ⟨hNoCenter keepA hKeepAMem, Or.inl hKeepAV⟩
        · rw [hEq]
          exact ⟨hNoCenter keepB hKeepBMem, Or.inr hKeepBV⟩
      · unfold Set.InjOn at hVertInj
        push Not at hVertInj
        rcases hVertInj with ⟨keepA, hKeepAMem, keepB, hKeepBMem, hSameV, hNeKeep⟩
        have hKeepAMem' : keepA ∈ partSet partFocus := hKeepAMem
        have hKeepBMem' : keepB ∈ partSet partFocus := hKeepBMem
        let deleted : Finset (Fin 11) := ((partSet partFocus).erase keepA).erase keepB
        have hDelCard : deleted.card ≤ 1 := by
          have hBIn : keepB ∈ (partSet partFocus).erase keepA :=
            Finset.mem_erase.mpr ⟨hNeKeep.symm, hKeepBMem'⟩
          rw [Finset.card_erase_of_mem hBIn, Finset.card_erase_of_mem hKeepAMem', hCardEq]
        refine ⟨deleted, hDelCard, Or.inr ?_⟩
        refine pentagon_farkas_single_vertex color deleted partFocus (pentagonVertexOf keepA)
          ⟨keepA, hNoCenter keepA hKeepAMem', rfl, (Finset.mem_filter.mp hKeepAMem').right⟩ ?_
        intro idx hNotDel hCol
        have hInPair : idx = keepA ∨ idx = keepB := by
          by_contra hNeither
          push Not at hNeither
          exact hNotDel (Finset.mem_erase.mpr ⟨hNeither.right,
            Finset.mem_erase.mpr ⟨hNeither.left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩⟩)
        rcases hInPair with hEq | hEq
        · rw [hEq]
          exact ⟨hNoCenter keepA hKeepAMem', rfl⟩
        · rw [hEq]
          exact ⟨hNoCenter keepB hKeepBMem', hSameV.symm⟩
    -- Branch C: `|centerPart| = 3`, `|partX| = 4`, `|partY| = 4`
    · push Not at hNonCenterTriple
      have hGeC : 3 ≤ (partSet centerPart).card := hSmall centerPart
      have hGeX : 4 ≤ (partSet partX).card := by
        have hA := hSmall partX
        have hB := hNonCenterTriple partX hNeCX.symm
        omega
      have hGeY : 4 ≤ (partSet partY).card := by
        have hA := hSmall partY
        have hB := hNonCenterTriple partY hNeCY.symm
        omega
      have hCardC : (partSet centerPart).card = 3 := by omega
      have hCardX : (partSet partX).card = 4 := by omega
      have hCardY : (partSet partY).card = 4 := by omega
      have hCenterIn : pentagonCenterIdx ∈ partSet centerPart :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hPairCard : ((partSet centerPart).erase pentagonCenterIdx).card = 2 := by
        rw [Finset.card_erase_of_mem hCenterIn, hCardC]
      rcases Finset.card_eq_two.mp hPairCard with ⟨idxA, idxB, hNeAB, hPairEq⟩
      have hAMem : idxA ∈ (partSet centerPart).erase pentagonCenterIdx := by rw [hPairEq]; simp
      have hBMem : idxB ∈ (partSet centerPart).erase pentagonCenterIdx := by rw [hPairEq]; simp
      have hANeC : idxA ≠ pentagonCenterIdx := (Finset.mem_erase.mp hAMem).left
      have hBNeC : idxB ≠ pentagonCenterIdx := (Finset.mem_erase.mp hBMem).left
      have hACol : color idxA = centerPart :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hAMem).right).right
      have hBCol : color idxB = centerPart :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hBMem).right).right
      have hCenterMembers : ∀ idx : Fin 11, color idx = centerPart →
          idx = pentagonCenterIdx ∨ idx = idxA ∨ idx = idxB := by
        intro idx hCol
        by_cases hC : idx = pentagonCenterIdx
        · exact Or.inl hC
        · have hIn : idx ∈ ({idxA, idxB} : Finset (Fin 11)) := by
            rw [← hPairEq]
            exact Finset.mem_erase.mpr ⟨hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCol⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
          exact Or.inr hIn
      -- Repeated pentagon vertex
      by_cases hSameV : pentagonVertexOf idxA = pentagonVertexOf idxB
      · refine ⟨{pentagonCenterIdx}, by simp, Or.inr ?_⟩
        refine pentagon_farkas_single_vertex color {pentagonCenterIdx} centerPart
          (pentagonVertexOf idxA) ⟨idxA, hANeC, rfl, hACol⟩ ?_
        intro idx hNotDel hCol
        rcases hCenterMembers idx hCol with rfl | rfl | rfl
        · exact absurd (Finset.mem_singleton_self _) hNotDel
        · exact ⟨hANeC, rfl⟩
        · exact ⟨hBNeC, hSameV.symm⟩
      -- Adjacent pentagon vertices (`B = A + 1` or `A = B + 1`)
      · by_cases hAdj :
            pentagonVertexOf idxB = pentagonVertexOf idxA + 1 ∨
            pentagonVertexOf idxA = pentagonVertexOf idxB + 1
        · rcases hAdj with hAB | hBA
          · rcases pentagon_avoiding_part color (pentagonVertexOf idxA) centerPart
                ⟨idxA, hANeC, rfl, hACol⟩ with ⟨partAvoidA, hNeAvoidA, hAvoidA⟩
            rcases pentagon_avoiding_part color (pentagonVertexOf idxA + 1) centerPart
                ⟨idxB, hBNeC, hAB, hBCol⟩ with ⟨partAvoidB, hNeAvoidB, hAvoidB⟩
            refine ⟨{pentagonCenterIdx}, by simp, Or.inr ?_⟩
            refine pentagon_farkas_edge color {pentagonCenterIdx} centerPart partAvoidA partAvoidB
              (pentagonVertexOf idxA) hNeAvoidA hNeAvoidB ?_
              (fun idx _ hCol => hAvoidA idx hCol) (fun idx _ hCol => hAvoidB idx hCol)
            intro idx hNotDel hCol
            rcases hCenterMembers idx hCol with rfl | rfl | rfl
            · exact absurd (Finset.mem_singleton_self _) hNotDel
            · exact ⟨hANeC, Or.inl rfl⟩
            · exact ⟨hBNeC, Or.inr hAB⟩
          · rcases pentagon_avoiding_part color (pentagonVertexOf idxB) centerPart
                ⟨idxB, hBNeC, rfl, hBCol⟩ with ⟨partAvoidA, hNeAvoidA, hAvoidA⟩
            rcases pentagon_avoiding_part color (pentagonVertexOf idxB + 1) centerPart
                ⟨idxA, hANeC, hBA, hACol⟩ with ⟨partAvoidB, hNeAvoidB, hAvoidB⟩
            refine ⟨{pentagonCenterIdx}, by simp, Or.inr ?_⟩
            refine pentagon_farkas_edge color {pentagonCenterIdx} centerPart partAvoidA partAvoidB
              (pentagonVertexOf idxB) hNeAvoidA hNeAvoidB ?_
              (fun idx _ hCol => hAvoidA idx hCol) (fun idx _ hCol => hAvoidB idx hCol)
            intro idx hNotDel hCol
            rcases hCenterMembers idx hCol with rfl | rfl | rfl
            · exact absurd (Finset.mem_singleton_self _) hNotDel
            · exact ⟨hANeC, Or.inr hBA⟩
            · exact ⟨hBNeC, Or.inl rfl⟩
        -- Non-adjacent distinct vertices `{rot, rot + 2}`
        · push Not at hAdj
          have hChordPair :
              ∃ (rot : ZMod 5) (keepBase keepChord : Fin 11),
                keepBase ≠ pentagonCenterIdx ∧ keepChord ≠ pentagonCenterIdx ∧
                pentagonVertexOf keepBase = rot ∧ pentagonVertexOf keepChord = rot + 2 ∧
                color keepBase = centerPart ∧ color keepChord = centerPart ∧
                (∀ idx : Fin 11, color idx = centerPart →
                  idx = pentagonCenterIdx ∨ idx = keepBase ∨ idx = keepChord) := by
            have hDiffBase : pentagonVertexOf idxB - pentagonVertexOf idxA ≠ 0 :=
              sub_ne_zero.mpr (Ne.symm hSameV)
            have hDiffAdj : pentagonVertexOf idxB - pentagonVertexOf idxA ≠ 1 := by
              intro hE
              apply hAdj.left
              calc
                pentagonVertexOf idxB = (pentagonVertexOf idxB - pentagonVertexOf idxA) + pentagonVertexOf idxA := by ring
                _ = pentagonVertexOf idxA + 1 := by rw [hE]; ring
            have hDiffBack : pentagonVertexOf idxB - pentagonVertexOf idxA ≠ 4 := by
              intro hE
              apply hAdj.right
              have hBackAdj : pentagonVertexOf idxB + 1 = pentagonVertexOf idxA := by
                have := congrArg (fun x => x + pentagonVertexOf idxA + 1) hE
                have hFive : (4 : ZMod 5) + 1 = 0 := by decide
                calc
                  pentagonVertexOf idxB + 1 = (pentagonVertexOf idxB - pentagonVertexOf idxA) + pentagonVertexOf idxA + 1 := by ring
                  _ = 4 + pentagonVertexOf idxA + 1 := by rw [hE]
                  _ = pentagonVertexOf idxA + (4 + 1) := by ring
                  _ = pentagonVertexOf idxA := by rw [hFive, add_zero]
              exact hBackAdj.symm
            rcases zmod_five_exhaust (pentagonVertexOf idxB - pentagonVertexOf idxA) with
                hD | hD | hD | hD | hD
            · exact absurd hD hDiffBase
            · exact absurd hD hDiffAdj
            · refine ⟨pentagonVertexOf idxA, idxA, idxB, hANeC, hBNeC, rfl, ?_, hACol, hBCol,
                hCenterMembers⟩
              calc
                pentagonVertexOf idxB = (pentagonVertexOf idxB - pentagonVertexOf idxA) + pentagonVertexOf idxA := by ring
                _ = pentagonVertexOf idxA + 2 := by rw [hD]; ring
            · refine ⟨pentagonVertexOf idxB, idxB, idxA, hBNeC, hANeC, rfl, ?_, hBCol, hACol, ?_⟩
              · have hFive : (3 : ZMod 5) + 2 = 0 := by decide
                calc
                  pentagonVertexOf idxA = pentagonVertexOf idxB - (pentagonVertexOf idxB - pentagonVertexOf idxA) := by ring
                  _ = pentagonVertexOf idxB - 3 := by rw [hD]
                  _ = pentagonVertexOf idxB + 2 - (3 + 2) := by ring
                  _ = pentagonVertexOf idxB + 2 := by rw [hFive, sub_zero]
              · intro idx hCol
                rcases hCenterMembers idx hCol with hE | hE | hE
                · exact Or.inl hE
                · exact Or.inr (Or.inr hE)
                · exact Or.inr (Or.inl hE)
            · exact absurd hD hDiffBack
          rcases hChordPair with ⟨rot, keepBase, keepChord, hKeepBaseNe, hKeepChordNe,
            hKeepBaseV, hKeepChordV, hKeepBaseCol, hKeepChordCol, hMembers⟩
          -- Find the twin copy `copyBase` of `rot`
          have hTwin : ∃ copyBase : Fin 11,
              copyBase ≠ pentagonCenterIdx ∧ copyBase ≠ keepBase ∧
              pentagonVertexOf copyBase = rot := by
            have hV := rot.val_lt
            let twinA : Fin 11 := ⟨2 * rot.val, by omega⟩
            let twinB : Fin 11 := ⟨2 * rot.val + 1, by omega⟩
            have hNeABTwin : twinA ≠ twinB := by
              intro hEq; have hVal := congrArg Fin.val hEq; simp only [twinA, twinB] at hVal; omega
            have hANeTen : twinA ≠ pentagonCenterIdx := by
              intro hEq; have hVal := congrArg Fin.val hEq
              simp only [pentagonCenterIdx, twinA] at hVal; omega
            have hBNeTen : twinB ≠ pentagonCenterIdx := by
              intro hEq; have hVal := congrArg Fin.val hEq
              simp only [pentagonCenterIdx, twinB] at hVal; omega
            have hAV : pentagonVertexOf twinA = rot := by
              dsimp [pentagonVertexOf, twinA]
              have hDiv : 2 * rot.val / 2 = rot.val := by omega
              rw [hDiv, ZMod.natCast_zmod_val]
            have hBV : pentagonVertexOf twinB = rot := by
              dsimp [pentagonVertexOf, twinB]
              have hDiv : (2 * rot.val + 1) / 2 = rot.val := by omega
              rw [hDiv, ZMod.natCast_zmod_val]
            by_cases hIsA : keepBase = twinA
            · exact ⟨twinB, hBNeTen, by rw [hIsA]; exact hNeABTwin.symm, hBV⟩
            · exact ⟨twinA, hANeTen, Ne.symm hIsA, hAV⟩
          rcases hTwin with ⟨copyBase, hCopyBaseNe, hCopyBaseDiff, hCopyBaseV⟩
          have hCopyBaseNotCenter : color copyBase ≠ centerPart := by
            intro hCol
            rcases hMembers copyBase hCol with hE | hE | hE
            · exact hCopyBaseNe hE
            · exact hCopyBaseDiff hE
            · have hV : rot = rot + 2 := hCopyBaseV.symm.trans (by rw [hE, hKeepChordV])
              have hChordNull : (0 : ZMod 5) = 2 := by
                have := congrArg (fun x => x - rot) hV
                simpa using this
              exact absurd hChordNull (by decide)
          rcases hCoverPart (color copyBase) with hBad | hInX | hInY
          · exact absurd hBad hCopyBaseNotCenter
          · rcases pentagon_blocked_aligned color rot centerPart partX partY
                hNeCX hNeCY hNeXY rfl hCardX keepBase keepChord hKeepBaseNe hKeepChordNe
                hKeepBaseV hKeepChordV hMembers hKeepBaseCol hKeepChordCol
                copyBase hCopyBaseNe hCopyBaseV hCopyBaseDiff hInX with
              ⟨deleted, hDelCard, hSep⟩
            exact ⟨deleted, hDelCard, Or.inr hSep⟩
          · rcases pentagon_blocked_aligned color rot centerPart partY partX
                hNeCY hNeCX hNeXY.symm rfl hCardY keepBase keepChord hKeepBaseNe hKeepChordNe
                hKeepBaseV hKeepChordV hMembers hKeepBaseCol hKeepChordCol
                copyBase hCopyBaseNe hCopyBaseV hCopyBaseDiff hInY with
              ⟨deleted, hDelCard, hSep⟩
            exact ⟨deleted, hDelCard, Or.inr hSep⟩

/-- Flagship planar counterexample for `(d, k, t) = (2, 3, 1)`: there exists an 11-point finite
subset of `ℝ^2` admitting no 1-tolerant 3-part Tverberg partition, proving `N(2, 3, 1) ≥ 12`. -/
theorem exists_planar_pentagon_witness :
    ∃ pts : Finset (Fin 2 → ℝ),
      pts.card = 11 ∧ ¬ HasTolerantTverbergPartition 2 3 1 pts :=
  exists_finset_witness_of_indexed_blocked (by omega) pentagonBase indexedMultisetBlocked_pentagon

end TolerantTverberg
