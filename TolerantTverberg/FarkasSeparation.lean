module

public import TolerantTverberg.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Farkas Separation, Perturbation Stability, and Face-Killing Certificates

This module develops the geometric separation machinery underlying our tolerant Tverberg lower
bounds:
- `AffineFunctional` and `FarkasSeparation`, proving that balanced affine functionals with strictly
  positive lower-bound sum certify an empty intersection of convex hulls;
- `exists_finset_witness_of_indexed_blocked`, lifting any Farkas-blocked finite multiset (indexed
  point family with repeated positions) to a genuine `Finset` of distinct points by an infinitesimal
  axis perturbation;
- `farkas_of_vertex_face` and `farkas_of_edge_face`, converting single-vertex and two-vertex
  supporting faces into explicit `FarkasSeparation` witnesses;
- `farkas_of_pullbackMatrix`, transporting `FarkasSeparation` along any linear coordinate change.
-/

set_option autoImplicit false

@[expose] public section

namespace TolerantTverberg

/-- An affine functional `pt ↦ ∑ coord, coeff coord * pt coord + offset` on `ℝ^dim`. -/
structure AffineFunctional (dim : ℕ) where
  coeff : Fin dim → ℝ
  offset : ℝ

namespace AffineFunctional

/-- Evaluate an affine functional at a point `pt ∈ ℝ^dim`. -/
def eval {dim : ℕ} (fn : AffineFunctional dim) (pt : Fin dim → ℝ) : ℝ :=
  (∑ coord : Fin dim, fn.coeff coord * pt coord) + fn.offset

/-- The identically vanishing affine functional. -/
def null {dim : ℕ} : AffineFunctional dim :=
  ⟨fun _ => 0, 0⟩

/-- Negation of an affine functional. -/
def neg {dim : ℕ} (fn : AffineFunctional dim) : AffineFunctional dim :=
  ⟨fun coord => -(fn.coeff coord), -fn.offset⟩

/-- Pointwise sum of two affine functionals. -/
def add {dim : ℕ} (fnA fnB : AffineFunctional dim) : AffineFunctional dim :=
  ⟨fun coord => fnA.coeff coord + fnB.coeff coord, fnA.offset + fnB.offset⟩

/-- Pointwise difference of two affine functionals. -/
def sub {dim : ℕ} (fnA fnB : AffineFunctional dim) : AffineFunctional dim :=
  ⟨fun coord => fnA.coeff coord - fnB.coeff coord, fnA.offset - fnB.offset⟩

/-- Scalar multiple of an affine functional. -/
def scale {dim : ℕ} (factor : ℝ) (fn : AffineFunctional dim) : AffineFunctional dim :=
  ⟨fun coord => factor * fn.coeff coord, factor * fn.offset⟩

@[simp] theorem eval_null {dim : ℕ} (pt : Fin dim → ℝ) :
    (null : AffineFunctional dim).eval pt = 0 := by
  simp [eval, null]

@[simp] theorem eval_neg {dim : ℕ} (fn : AffineFunctional dim) (pt : Fin dim → ℝ) :
    (neg fn).eval pt = -(fn.eval pt) := by
  simp only [eval, neg, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp] theorem eval_add {dim : ℕ} (fnA fnB : AffineFunctional dim) (pt : Fin dim → ℝ) :
    (add fnA fnB).eval pt = fnA.eval pt + fnB.eval pt := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_sub {dim : ℕ} (fnA fnB : AffineFunctional dim) (pt : Fin dim → ℝ) :
    (sub fnA fnB).eval pt = fnA.eval pt - fnB.eval pt := by
  simp only [eval, sub, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem eval_scale {dim : ℕ} (factor : ℝ) (fn : AffineFunctional dim) (pt : Fin dim → ℝ) :
    (scale factor fn).eval pt = factor * fn.eval pt := by
  simp only [eval, scale, mul_assoc, ← Finset.mul_sum]
  ring

/-- Convex combinations preserve `AffineFunctional.eval`. -/
theorem eval_convex_combo {dim : ℕ} (fn : AffineFunctional dim)
    {ptA ptB : Fin dim → ℝ} {weightA weightB : ℝ} (hSum : weightA + weightB = 1) :
    fn.eval (weightA • ptA + weightB • ptB) =
      weightA * fn.eval ptA + weightB * fn.eval ptB := by
  simp only [eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hLinear :
      ∑ coord : Fin dim, fn.coeff coord * (weightA * ptA coord + weightB * ptB coord) =
        weightA * (∑ coord : Fin dim, fn.coeff coord * ptA coord) +
          weightB * (∑ coord : Fin dim, fn.coeff coord * ptB coord) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun coord _ => ?_
    ring
  rw [hLinear]
  calc
    weightA * (∑ coord : Fin dim, fn.coeff coord * ptA coord) +
        weightB * (∑ coord : Fin dim, fn.coeff coord * ptB coord) + fn.offset
      = weightA * (∑ coord : Fin dim, fn.coeff coord * ptA coord) +
          weightB * (∑ coord : Fin dim, fn.coeff coord * ptB coord) +
          (weightA + weightB) * fn.offset := by rw [hSum, one_mul]
    _ = weightA * ((∑ coord : Fin dim, fn.coeff coord * ptA coord) + fn.offset) +
          weightB * ((∑ coord : Fin dim, fn.coeff coord * ptB coord) + fn.offset) := by ring

/-- Lower half-spaces of an affine functional are convex. -/
theorem convex_ge {dim : ℕ} (fn : AffineFunctional dim) (bound : ℝ) :
    Convex ℝ {pt : Fin dim → ℝ | bound ≤ fn.eval pt} := by
  intro ptA hA ptB hB weightA weightB hWA hWB hSum
  simp only [Set.mem_ofPred_eq] at hA hB ⊢
  rw [eval_convex_combo fn hSum]
  calc
    bound = (weightA + weightB) * bound := by rw [hSum, one_mul]
    _ = weightA * bound + weightB * bound := by ring
    _ ≤ weightA * fn.eval ptA + weightB * fn.eval ptB := by
      exact add_le_add (mul_le_mul_of_nonneg_left hA hWA) (mul_le_mul_of_nonneg_left hB hWB)

/-- An affine lower bound on a set extends to its convex hull. -/
theorem eval_ge_on_convexHull {dim : ℕ} (fn : AffineFunctional dim) {ptsSet : Set (Fin dim → ℝ)}
    {bound : ℝ} (hBound : ∀ pt ∈ ptsSet, bound ≤ fn.eval pt) :
    ∀ pt ∈ convexHull ℝ ptsSet, bound ≤ fn.eval pt :=
  convexHull_min hBound (convex_ge fn bound)

end AffineFunctional

/-- A Farkas separation certificate for `parts` families of points in `ℝ^dim`: balanced affine
functionals summing to identically zero whose per-part lower bounds have strictly positive sum. -/
def FarkasSeparation (dim parts : ℕ) (families : Fin parts → Set (Fin dim → ℝ)) : Prop :=
  ∃ (fn : Fin parts → AffineFunctional dim) (lower : Fin parts → ℝ),
    (∀ coord : Fin dim, ∑ part : Fin parts, (fn part).coeff coord = 0) ∧
    (∑ part : Fin parts, (fn part).offset = 0) ∧
    (0 < ∑ part : Fin parts, lower part) ∧
    (∀ part : Fin parts, ∀ pt ∈ families part, lower part ≤ (fn part).eval pt)

/-- A Farkas separation certificate rules out any common point in the convex hulls of the families. -/
theorem not_nonempty_iInter_convexHull_of_farkas {dim parts : ℕ}
    {families : Fin parts → Set (Fin dim → ℝ)}
    (hSep : FarkasSeparation dim parts families) :
    ¬ (⋂ part : Fin parts, convexHull ℝ (families part)).Nonempty := by
  rcases hSep with ⟨fn, lower, hCoeff, hOffset, hPos, hLower⟩
  rintro ⟨commonPt, hCommon⟩
  have hSumGe : ∑ part : Fin parts, lower part ≤ ∑ part : Fin parts, (fn part).eval commonPt := by
    refine Finset.sum_le_sum fun part _ => ?_
    exact AffineFunctional.eval_ge_on_convexHull (fn part) (hLower part) commonPt
      (Set.mem_iInter.mp hCommon part)
  have hSumNull : ∑ part : Fin parts, (fn part).eval commonPt = 0 := by
    simp only [AffineFunctional.eval, Finset.sum_add_distrib]
    rw [hOffset, add_zero, Finset.sum_comm]
    refine Finset.sum_eq_zero fun coord _ => ?_
    rw [← Finset.sum_mul, hCoeff coord, zero_mul]
  linarith

/-- An indexed multiset `base : Fin count → (Fin dim → ℝ)` is `tol`-blocked for `parts` parts if
every `parts`-coloring admits a deletion of at most `tol` indices that either empties some color
class or yields a `FarkasSeparation` certificate on the surviving color classes. -/
def IndexedMultisetBlocked (dim parts tol count : ℕ) (base : Fin count → (Fin dim → ℝ)) : Prop :=
  ∀ color : Fin count → Fin parts,
    ∃ deleted : Finset (Fin count), deleted.card ≤ tol ∧
      ((∃ part : Fin parts,
          (Finset.univ.filter fun idx => idx ∉ deleted ∧ color idx = part) = ∅) ∨
        FarkasSeparation dim parts
          (fun part => base '' {idx : Fin count | idx ∉ deleted ∧ color idx = part}))

/-- Linear coordinate transformation given by a `dim × dim` real matrix. -/
def applyMatrix {dim : ℕ} (mat : Fin dim → Fin dim → ℝ) (pt : Fin dim → ℝ) : Fin dim → ℝ :=
  fun row => ∑ col : Fin dim, mat row col * pt col

/-- Pullback of an affine functional along a linear map `applyMatrix mat`. -/
def pullbackMatrix {dim : ℕ} (mat : Fin dim → Fin dim → ℝ) (fn : AffineFunctional dim) :
    AffineFunctional dim :=
  ⟨fun col => ∑ row : Fin dim, fn.coeff row * mat row col, fn.offset⟩

theorem eval_pullbackMatrix {dim : ℕ} (mat : Fin dim → Fin dim → ℝ)
    (fn : AffineFunctional dim) (pt : Fin dim → ℝ) :
    (pullbackMatrix mat fn).eval pt = fn.eval (applyMatrix mat pt) := by
  simp only [AffineFunctional.eval, pullbackMatrix, applyMatrix]
  congr 1
  trans ∑ col : Fin dim, ∑ row : Fin dim, fn.coeff row * mat row col * pt col
  · refine Finset.sum_congr rfl fun col _ => ?_
    rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    ring

/-- Farkas separation pulls back along any linear transformation `applyMatrix mat`. -/
theorem farkas_of_pullbackMatrix {dim parts : ℕ} (mat : Fin dim → Fin dim → ℝ)
    {families : Fin parts → Set (Fin dim → ℝ)}
    (hSep : FarkasSeparation dim parts (fun part => applyMatrix mat '' families part)) :
    FarkasSeparation dim parts families := by
  rcases hSep with ⟨fn, lower, hCoeff, hOffset, hPos, hLower⟩
  refine ⟨fun part => pullbackMatrix mat (fn part), lower, ?_, hOffset, hPos, ?_⟩
  · intro col
    simp only [pullbackMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun row _ => ?_
    rw [← Finset.sum_mul, hCoeff row, zero_mul]
  · intro part pt hPt
    rw [eval_pullbackMatrix]
    exact hLower part (applyMatrix mat pt) ⟨pt, hPt, rfl⟩

/-- Single-vertex face killing: if `sep` is nonpositive on `families partFocus` and bounded below
by `gap > 0` on `families partOther` for some `partOther ≠ partFocus`, then `FarkasSeparation`
holds. -/
theorem farkas_of_vertex_face {dim parts : ℕ}
    {families : Fin parts → Set (Fin dim → ℝ)}
    (partFocus partOther : Fin parts) (hNe : partOther ≠ partFocus)
    (sep : AffineFunctional dim) (gap : ℝ) (hGap : 0 < gap)
    (hFocus : ∀ pt ∈ families partFocus, sep.eval pt ≤ 0)
    (hOther : ∀ pt ∈ families partOther, gap ≤ sep.eval pt) :
    FarkasSeparation dim parts families := by
  classical
  let fn : Fin parts → AffineFunctional dim := fun part =>
    if part = partOther then sep
    else if part = partFocus then AffineFunctional.neg sep
    else AffineFunctional.null
  let lower : Fin parts → ℝ := fun part =>
    if part = partOther then gap else 0
  refine ⟨fn, lower, ?_, ?_, ?_, ?_⟩
  · intro coord
    have hSplit :
        ∀ part : Fin parts, (fn part).coeff coord =
          (if part = partOther then sep.coeff coord else 0) +
            (if part = partFocus then -(sep.coeff coord) else 0) := by
      intro part
      by_cases hA : part = partOther
      · subst hA
        simp [fn, hNe]
      · by_cases hB : part = partFocus
        · subst hB
          simp [fn, hA, AffineFunctional.neg]
        · simp [fn, hA, hB, AffineFunctional.null]
    simp only [hSplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hSplit :
        ∀ part : Fin parts, (fn part).offset =
          (if part = partOther then sep.offset else 0) +
            (if part = partFocus then -sep.offset else 0) := by
      intro part
      by_cases hA : part = partOther
      · subst hA
        simp [fn, hNe]
      · by_cases hB : part = partFocus
        · subst hB
          simp [fn, hA, AffineFunctional.neg]
        · simp [fn, hA, hB, AffineFunctional.null]
    simp only [hSplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp [lower, hGap]
  · intro part pt hPt
    by_cases hA : part = partOther
    · subst hA
      simp only [fn, lower, ↓reduceIte]
      exact hOther pt hPt
    · by_cases hB : part = partFocus
      · subst hB
        simp only [fn, lower, hA, ↓reduceIte, AffineFunctional.eval_neg]
        linarith [hFocus pt hPt]
      · simp [fn, lower, hA, hB]

/-- Two-vertex edge face killing: if `partFocus` is supported on `{ptA, ptB}` (`ptA ≠ ptB`),
`sep` vanishes on `{ptA, ptB}` and is at least `eta > 0` elsewhere, `partAvoidA ≠ partFocus`
avoids `ptA`, `partAvoidB ≠ partFocus` avoids `ptB` (with `partAvoidA = partAvoidB` allowed), and
both avoiding families lie inside a finite vertex pool `verts`, then `FarkasSeparation` holds. -/
theorem farkas_of_edge_face {dim parts : ℕ}
    {families : Fin parts → Set (Fin dim → ℝ)}
    (verts : Finset (Fin dim → ℝ))
    (partFocus partAvoidA partAvoidB : Fin parts)
    (hNeA : partAvoidA ≠ partFocus) (hNeB : partAvoidB ≠ partFocus)
    (ptA ptB : Fin dim → ℝ) (hPtNe : ptA ≠ ptB)
    (sep : AffineFunctional dim) (eta : ℝ) (hEta : 0 < eta)
    (hFocus : ∀ pt ∈ families partFocus, pt = ptA ∨ pt = ptB)
    (hSepA : sep.eval ptA = 0) (hSepB : sep.eval ptB = 0)
    (hAvoidA : ∀ pt ∈ families partAvoidA, pt ∈ verts ∧ (pt = ptB ∨ eta ≤ sep.eval pt))
    (hAvoidB : ∀ pt ∈ families partAvoidB, pt ∈ verts ∧ (pt = ptA ∨ eta ≤ sep.eval pt)) :
    FarkasSeparation dim parts families := by
  classical
  have hDiffExists : ∃ diffCoord : Fin dim, ptA diffCoord ≠ ptB diffCoord := by
    by_contra hAllEq
    push Not at hAllEq
    exact hPtNe (funext hAllEq)
  rcases hDiffExists with ⟨diffCoord, hDiff⟩
  let denom : ℝ := ptA diffCoord - ptB diffCoord
  have hDenomNe : denom ≠ 0 := sub_ne_zero.mpr hDiff
  let baryA : AffineFunctional dim :=
    ⟨fun coord => if coord = diffCoord then 1 / denom else 0, -(ptB diffCoord) / denom⟩
  let baryB : AffineFunctional dim :=
    ⟨fun coord => if coord = diffCoord then -(1 / denom) else 0, ptA diffCoord / denom⟩
  have hEvalBaryA : ∀ pt : Fin dim → ℝ, baryA.eval pt = (pt diffCoord - ptB diffCoord) / denom := by
    intro pt
    simp only [AffineFunctional.eval, baryA, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have hEvalBaryB : ∀ pt : Fin dim → ℝ, baryB.eval pt = (ptA diffCoord - pt diffCoord) / denom := by
    intro pt
    simp only [AffineFunctional.eval, baryB, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  have hBaryAA : baryA.eval ptA = 1 := by
    rw [hEvalBaryA]
    exact div_self hDenomNe
  have hBaryAB : baryA.eval ptB = 0 := by
    rw [hEvalBaryA, sub_self, zero_div]
  have hBaryBA : baryB.eval ptA = 0 := by
    rw [hEvalBaryB, sub_self, zero_div]
  have hBaryBB : baryB.eval ptB = 1 := by
    rw [hEvalBaryB]
    exact div_self hDenomNe
  let valPool : Finset ℝ :=
    insert 0 (verts.image fun pt => max (baryA.eval pt) (baryB.eval pt))
  let maxVal : ℝ := valPool.max' (Finset.insert_nonempty _ _)
  have hMaxNonneg : 0 ≤ maxVal := Finset.le_max' valPool 0 (Finset.mem_insert_self _ _)
  have hBaryALe : ∀ pt ∈ verts, baryA.eval pt ≤ maxVal := by
    intro pt hPt
    have hMem : max (baryA.eval pt) (baryB.eval pt) ∈ valPool :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pt, hPt, rfl⟩)
    exact (le_max_left _ _).trans (Finset.le_max' valPool _ hMem)
  have hBaryBLe : ∀ pt ∈ verts, baryB.eval pt ≤ maxVal := by
    intro pt hPt
    have hMem : max (baryA.eval pt) (baryB.eval pt) ∈ valPool :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pt, hPt, rfl⟩)
    exact (le_max_right _ _).trans (Finset.le_max' valPool _ hMem)
  let scaleM : ℝ := maxVal / eta
  have hScaleNonneg : 0 ≤ scaleM := div_nonneg hMaxNonneg hEta.le
  let fnA : AffineFunctional dim :=
    AffineFunctional.sub (AffineFunctional.scale scaleM sep) baryA
  let fnB : AffineFunctional dim :=
    AffineFunctional.sub (AffineFunctional.scale scaleM sep) baryB
  let fnFocus : AffineFunctional dim :=
    AffineFunctional.neg (AffineFunctional.add fnA fnB)
  have hFnANonneg : ∀ pt ∈ families partAvoidA, 0 ≤ fnA.eval pt := by
    intro pt hPt
    rcases hAvoidA pt hPt with ⟨hVert, hEqOrGe⟩
    simp only [fnA, AffineFunctional.eval_sub, AffineFunctional.eval_scale]
    rcases hEqOrGe with rfl | hGe
    · rw [hSepB, hBaryAB]
      linarith
    · have hMul : maxVal ≤ scaleM * sep.eval pt := by
        calc
          maxVal = scaleM * eta := by
            dsimp [scaleM]
            field_simp [hEta.ne']
          _ ≤ scaleM * sep.eval pt := mul_le_mul_of_nonneg_left hGe hScaleNonneg
      linarith [hBaryALe pt hVert]
  have hFnBNonneg : ∀ pt ∈ families partAvoidB, 0 ≤ fnB.eval pt := by
    intro pt hPt
    rcases hAvoidB pt hPt with ⟨hVert, hEqOrGe⟩
    simp only [fnB, AffineFunctional.eval_sub, AffineFunctional.eval_scale]
    rcases hEqOrGe with rfl | hGe
    · rw [hSepA, hBaryBA]
      linarith
    · have hMul : maxVal ≤ scaleM * sep.eval pt := by
        calc
          maxVal = scaleM * eta := by
            dsimp [scaleM]
            field_simp [hEta.ne']
          _ ≤ scaleM * sep.eval pt := mul_le_mul_of_nonneg_left hGe hScaleNonneg
      linarith [hBaryBLe pt hVert]
  have hFnFocusA : fnFocus.eval ptA = 1 := by
    simp only [fnFocus, fnA, fnB, AffineFunctional.eval_neg, AffineFunctional.eval_add,
      AffineFunctional.eval_sub, AffineFunctional.eval_scale, hSepA, hBaryAA, hBaryBA]
    ring
  have hFnFocusB : fnFocus.eval ptB = 1 := by
    simp only [fnFocus, fnA, fnB, AffineFunctional.eval_neg, AffineFunctional.eval_add,
      AffineFunctional.eval_sub, AffineFunctional.eval_scale, hSepB, hBaryAB, hBaryBB]
    ring
  let fn : Fin parts → AffineFunctional dim := fun part =>
    AffineFunctional.add
      (AffineFunctional.add
        (if part = partFocus then fnFocus else AffineFunctional.null)
        (if part = partAvoidA then fnA else AffineFunctional.null))
      (if part = partAvoidB then fnB else AffineFunctional.null)
  let lower : Fin parts → ℝ := fun part => if part = partFocus then 1 else 0
  refine ⟨fn, lower, ?_, ?_, ?_, ?_⟩
  · intro coord
    have hTerm :
        ∀ part : Fin parts, (fn part).coeff coord =
          (if part = partFocus then fnFocus.coeff coord else 0) +
            (if part = partAvoidA then fnA.coeff coord else 0) +
            (if part = partAvoidB then fnB.coeff coord else 0) := by
      intro part
      simp only [fn, AffineFunctional.add]
      split_ifs <;> simp [AffineFunctional.null]
    simp only [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [fnFocus, AffineFunctional.neg, AffineFunctional.add]
    ring
  · have hTerm :
        ∀ part : Fin parts, (fn part).offset =
          (if part = partFocus then fnFocus.offset else 0) +
            (if part = partAvoidA then fnA.offset else 0) +
            (if part = partAvoidB then fnB.offset else 0) := by
      intro part
      simp only [fn, AffineFunctional.add]
      split_ifs <;> simp [AffineFunctional.null]
    simp only [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [fnFocus, AffineFunctional.neg, AffineFunctional.add]
    ring
  · simp [lower]
  · intro part pt hPt
    by_cases hF : part = partFocus
    · subst hF
      simp only [fn, lower, ↓reduceIte, hNeA.symm, hNeB.symm, AffineFunctional.eval_add,
        AffineFunctional.eval_null, add_zero]
      rcases hFocus pt hPt with rfl | rfl
      · linarith [hFnFocusA]
      · linarith [hFnFocusB]
    · simp only [fn, lower, hF, ↓reduceIte, AffineFunctional.eval_add, AffineFunctional.eval_null,
        zero_add]
      have hTermA :
          0 ≤ (if part = partAvoidA then fnA else AffineFunctional.null).eval pt := by
        by_cases hA : part = partAvoidA
        · subst hA
          simpa using hFnANonneg pt hPt
        · simp [hA]
      have hTermB :
          0 ≤ (if part = partAvoidB then fnB else AffineFunctional.null).eval pt := by
        by_cases hB : part = partAvoidB
        · subst hB
          simpa using hFnBNonneg pt hPt
        · simp [hB]
      linarith

/-- Perturbation of an indexed base family along the leading coordinate axis. -/
def shiftAlongAxis {dim count : ℕ} (hDim : 0 < dim) (base : Fin count → (Fin dim → ℝ))
    (delta : ℝ) (idx : Fin count) (coord : Fin dim) : ℝ :=
  if coord = ⟨0, hDim⟩ then base idx coord + (idx.val : ℝ) * delta else base idx coord

theorem eval_shiftAlongAxis {dim count : ℕ} (hDim : 0 < dim)
    (base : Fin count → (Fin dim → ℝ)) (delta : ℝ)
    (fn : AffineFunctional dim) (idx : Fin count) :
    fn.eval (shiftAlongAxis hDim base delta idx) =
      fn.eval (base idx) + fn.coeff ⟨0, hDim⟩ * ((idx.val : ℝ) * delta) := by
  simp only [AffineFunctional.eval, shiftAlongAxis]
  have hSum :
      ∑ coord : Fin dim,
          fn.coeff coord *
            (if coord = ⟨0, hDim⟩ then base idx coord + (idx.val : ℝ) * delta
              else base idx coord) =
        (∑ coord : Fin dim, fn.coeff coord * base idx coord) +
          fn.coeff ⟨0, hDim⟩ * ((idx.val : ℝ) * delta) := by
    have hRewrite :
        ∀ coord : Fin dim,
          fn.coeff coord *
              (if coord = ⟨0, hDim⟩ then base idx coord + (idx.val : ℝ) * delta
                else base idx coord) =
            fn.coeff coord * base idx coord +
              (if coord = ⟨0, hDim⟩ then fn.coeff coord * ((idx.val : ℝ) * delta) else 0) := by
      intro coord
      split_ifs
      · ring
      · ring
    simp only [hRewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hSum]
  ring

/-- Perturbation Stability Lemma: any Farkas-blocked indexed multiset in `ℝ^dim` (`1 ≤ dim`)
perturbs to a genuine `Finset` of `count` distinct points with no `tol`-tolerant `parts`-part
Tverberg partition. -/
theorem exists_finset_witness_of_indexed_blocked {dim parts tol count : ℕ}
    (hDim : 0 < dim) (base : Fin count → (Fin dim → ℝ))
    (hBlocked : IndexedMultisetBlocked dim parts tol count base) :
    ∃ pts : Finset (Fin dim → ℝ),
      pts.card = count ∧ ¬ HasTolerantTverbergPartition dim parts tol pts := by
  classical
  let colorRadius : (Fin count → Fin parts) → ℝ := fun color =>
    if hFarkas :
        ∃ deleted : Finset (Fin count), deleted.card ≤ tol ∧
          FarkasSeparation dim parts
            (fun part => base '' {idx : Fin count | idx ∉ deleted ∧ color idx = part}) then
      let deleted := Classical.choose hFarkas
      let hSep := (Classical.choose_spec hFarkas).right
      let fn := Classical.choose hSep
      let lower := Classical.choose (Classical.choose_spec hSep)
      (∑ part : Fin parts, lower part) /
        (1 + (∑ part : Fin parts, |(fn part).coeff ⟨0, hDim⟩|) * (count : ℝ))
    else
      1
  have hColorRadiusPos : ∀ color : Fin count → Fin parts, 0 < colorRadius color := by
    intro color
    dsimp [colorRadius]
    split_ifs with hFarkas
    · have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hFarkas).right)
      have hNum : 0 < ∑ part : Fin parts, Classical.choose (Classical.choose_spec (Classical.choose_spec hFarkas).right) part :=
        hSpec.right.right.left
      have hSumNonneg :
          0 ≤ ∑ part : Fin parts,
            |(Classical.choose (Classical.choose_spec hFarkas).right part).coeff ⟨0, hDim⟩| :=
        Finset.sum_nonneg fun part _ => abs_nonneg _
      have hDenom :
          0 < 1 + (∑ part : Fin parts,
            |(Classical.choose (Classical.choose_spec hFarkas).right part).coeff ⟨0, hDim⟩|) *
            (count : ℝ) := by
        have hMul : 0 ≤ (∑ part : Fin parts,
            |(Classical.choose (Classical.choose_spec hFarkas).right part).coeff ⟨0, hDim⟩|) *
            (count : ℝ) := mul_nonneg hSumNonneg (Nat.cast_nonneg count)
        linarith
      exact div_pos hNum hDenom
    · exact zero_lt_one
  let badRatios : Finset ℝ :=
    (Finset.univ : Finset (Fin count × Fin count)).image fun pair =>
      (base pair.snd ⟨0, hDim⟩ - base pair.fst ⟨0, hDim⟩) /
        ((pair.fst.val : ℝ) - (pair.snd.val : ℝ))
  let posBad : Finset ℝ := badRatios.filter fun val => 0 < val
  let radiusPool : Finset ℝ :=
    insert 1 ((Finset.univ.image colorRadius) ∪ posBad)
  let cap : ℝ := radiusPool.min' (Finset.insert_nonempty _ _)
  have hCapPos : 0 < cap := by
    have hMem : cap ∈ radiusPool := Finset.min'_mem radiusPool (Finset.insert_nonempty _ _)
    simp only [radiusPool, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, posBad, Finset.mem_filter] at hMem
    rcases hMem with hEq | (⟨color, hEq⟩ | ⟨_, hPos⟩)
    · rw [hEq]
      exact zero_lt_one
    · rw [← hEq]
      exact hColorRadiusPos color
    · exact hPos
  let delta : ℝ := cap / 2
  have hDeltaPos : 0 < delta := half_pos hCapPos
  have hDeltaLtCap : delta < cap := half_lt_self hCapPos
  have hDeltaLtRadius : ∀ color : Fin count → Fin parts, delta < colorRadius color := by
    intro color
    have hLe : cap ≤ colorRadius color :=
      Finset.min'_le radiusPool (colorRadius color)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨color, Finset.mem_univ color, rfl⟩)))
    exact lt_of_lt_of_le hDeltaLtCap hLe
  have hShiftInj : Function.Injective (shiftAlongAxis hDim base delta) := by
    intro idxA idxB hEq
    by_contra hNe
    have hCoordEq := congrFun hEq ⟨0, hDim⟩
    simp only [shiftAlongAxis, ↓reduceIte] at hCoordEq
    have hValNe : (idxA.val : ℝ) - (idxB.val : ℝ) ≠ 0 := by
      intro hSub
      have hNatEq : idxA.val = idxB.val := by
        have hCast : (idxA.val : ℝ) = (idxB.val : ℝ) := sub_eq_zero.mp hSub
        exact Nat.cast_injective hCast
      exact hNe (Fin.ext hNatEq)
    have hDeltaEq :
        delta = (base idxB ⟨0, hDim⟩ - base idxA ⟨0, hDim⟩) /
          ((idxA.val : ℝ) - (idxB.val : ℝ)) := by
      field_simp [hValNe]
      linarith
    have hInBad : delta ∈ posBad := by
      refine Finset.mem_filter.mpr ⟨?_, hDeltaPos⟩
      refine Finset.mem_image.mpr ⟨(idxA, idxB), Finset.mem_univ _, hDeltaEq.symm⟩
    have hCapLe : cap ≤ delta :=
      Finset.min'_le radiusPool delta
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hInBad))
    linarith
  let pts : Finset (Fin dim → ℝ) := Finset.univ.image (shiftAlongAxis hDim base delta)
  refine ⟨pts, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hShiftInj, Finset.card_fin]
  · rintro ⟨colorPts, hColorPts⟩
    let color : Fin count → Fin parts := fun idx => colorPts (shiftAlongAxis hDim base delta idx)
    have hSurvivingEq :
        ∀ (deleted : Finset (Fin count)) (part : Fin parts),
          ((pts.filter fun pt =>
              pt ∉ deleted.image (shiftAlongAxis hDim base delta) ∧ colorPts pt = part :
              Finset (Fin dim → ℝ)) : Set (Fin dim → ℝ)) =
            (shiftAlongAxis hDim base delta) ''
              {idx : Fin count | idx ∉ deleted ∧ color idx = part} := by
      intro deleted part
      ext pt
      simp only [Finset.mem_coe, Finset.mem_filter, pts, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_image, Set.mem_ofPred_eq, color]
      constructor
      · rintro ⟨⟨idx, rfl⟩, hNotDel, hCol⟩
        refine ⟨idx, ⟨fun hIn => hNotDel ⟨idx, hIn, rfl⟩, hCol⟩, rfl⟩
      · rintro ⟨idx, ⟨hNotIn, hCol⟩, rfl⟩
        refine ⟨⟨idx, rfl⟩, ?_, hCol⟩
        rintro ⟨other, hOtherIn, hOtherEq⟩
        exact hNotIn (hShiftInj hOtherEq ▸ hOtherIn)
    by_cases hEmpty :
        ∃ deleted : Finset (Fin count), deleted.card ≤ tol ∧
          ∃ part : Fin parts,
            (Finset.univ.filter fun idx => idx ∉ deleted ∧ color idx = part) = ∅
    · rcases hEmpty with ⟨deleted, hDelCard, partEmpty, hPartEmpty⟩
      let deletedPts : Finset (Fin dim → ℝ) := deleted.image (shiftAlongAxis hDim base delta)
      have hDelSub : deletedPts ⊆ pts := Finset.image_subset_image (Finset.subset_univ deleted)
      have hDelPtsCard : deletedPts.card ≤ tol := Finset.card_image_le.trans hDelCard
      rcases hColorPts deletedPts hDelSub hDelPtsCard with ⟨commonPt, hCommon⟩
      have hMem := Set.mem_iInter.mp hCommon partEmpty
      rw [hSurvivingEq deleted partEmpty] at hMem
      have hSetEmpty : {idx : Fin count | idx ∉ deleted ∧ color idx = partEmpty} = ∅ := by
        ext idx
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hCond
        have hIn : idx ∈ Finset.univ.filter fun j => j ∉ deleted ∧ color j = partEmpty :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hCond⟩
        rw [hPartEmpty] at hIn
        exact Finset.notMem_empty idx hIn
      rw [hSetEmpty, Set.image_empty, convexHull_empty] at hMem
      exact hMem
    · have hFarkas :
          ∃ deleted : Finset (Fin count), deleted.card ≤ tol ∧
            FarkasSeparation dim parts
              (fun part => base '' {idx : Fin count | idx ∉ deleted ∧ color idx = part}) := by
        rcases hBlocked color with ⟨deleted, hDelCard, hEmptyOrSep⟩
        rcases hEmptyOrSep with hEmp | hSep
        · exact absurd ⟨deleted, hDelCard, hEmp⟩ hEmpty
        · exact ⟨deleted, hDelCard, hSep⟩
      let deleted : Finset (Fin count) := Classical.choose hFarkas
      have hDelCard : deleted.card ≤ tol := (Classical.choose_spec hFarkas).left
      have hSep := (Classical.choose_spec hFarkas).right
      let fn : Fin parts → AffineFunctional dim := Classical.choose hSep
      let lower : Fin parts → ℝ := Classical.choose (Classical.choose_spec hSep)
      have hSpec := Classical.choose_spec (Classical.choose_spec hSep)
      have hCoeff := hSpec.left
      have hOffset := hSpec.right.left
      have hLowerBound := hSpec.right.right.right
      have hDeltaBound :
          delta <
            (∑ part : Fin parts, lower part) /
              (1 + (∑ part : Fin parts, |(fn part).coeff ⟨0, hDim⟩|) * (count : ℝ)) := by
        have hLt := hDeltaLtRadius color
        dsimp [colorRadius] at hLt
        rw [dite_eq_left hFarkas] at hLt
        exact hLt
      let lowerPerturbed : Fin parts → ℝ := fun part =>
        lower part - |(fn part).coeff ⟨0, hDim⟩| * (count : ℝ) * delta
      have hPerturbedPos : 0 < ∑ part : Fin parts, lowerPerturbed part := by
        simp only [lowerPerturbed, Finset.sum_sub_distrib, ← Finset.sum_mul]
        set absSum : ℝ := ∑ part : Fin parts, |(fn part).coeff ⟨0, hDim⟩|
        have hAbsNonneg : 0 ≤ absSum := Finset.sum_nonneg fun part _ => abs_nonneg _
        have hDenomPos : 0 < 1 + absSum * (count : ℝ) := by
          have hProd : 0 ≤ absSum * (count : ℝ) := mul_nonneg hAbsNonneg (Nat.cast_nonneg count)
          linarith
        have hMulLt : (1 + absSum * (count : ℝ)) * delta < ∑ part : Fin parts, lower part := by
          have h := (lt_div_iff₀ hDenomPos).mp hDeltaBound
          linarith
        linarith
      have hSepPerturbed :
          FarkasSeparation dim parts
            (fun part =>
              (shiftAlongAxis hDim base delta) ''
                {idx : Fin count | idx ∉ deleted ∧ color idx = part}) := by
        refine ⟨fn, lowerPerturbed, hCoeff, hOffset, hPerturbedPos, ?_⟩
        intro part pt hPt
        rcases hPt with ⟨idx, hIdx, rfl⟩
        rw [eval_shiftAlongAxis]
        have hBaseGe : lower part ≤ (fn part).eval (base idx) :=
          hLowerBound part (base idx) ⟨idx, hIdx, rfl⟩
        have hIdxLe : (idx.val : ℝ) ≤ (count : ℝ) := Nat.cast_le.mpr idx.isLt.le
        have hShiftBound :
            -(|(fn part).coeff ⟨0, hDim⟩| * (count : ℝ) * delta) ≤
              (fn part).coeff ⟨0, hDim⟩ * ((idx.val : ℝ) * delta) := by
          have hNegAbs : -|(fn part).coeff ⟨0, hDim⟩| ≤ (fn part).coeff ⟨0, hDim⟩ :=
            neg_abs_le _
          have hNonneg : 0 ≤ (idx.val : ℝ) * delta :=
            mul_nonneg (Nat.cast_nonneg idx.val) hDeltaPos.le
          have hBoundA :
              -(|(fn part).coeff ⟨0, hDim⟩| * ((idx.val : ℝ) * delta)) ≤
                (fn part).coeff ⟨0, hDim⟩ * ((idx.val : ℝ) * delta) := by
            have := mul_le_mul_of_nonneg_right hNegAbs hNonneg
            linarith
          have hBoundB :
              |(fn part).coeff ⟨0, hDim⟩| * ((idx.val : ℝ) * delta) ≤
                |(fn part).coeff ⟨0, hDim⟩| * (count : ℝ) * delta := by
            have hA : (idx.val : ℝ) * delta ≤ (count : ℝ) * delta :=
              mul_le_mul_of_nonneg_right hIdxLe hDeltaPos.le
            have hB := mul_le_mul_of_nonneg_left hA (abs_nonneg ((fn part).coeff ⟨0, hDim⟩))
            linarith
          linarith
        dsimp [lowerPerturbed]
        linarith
      let deletedPts : Finset (Fin dim → ℝ) := deleted.image (shiftAlongAxis hDim base delta)
      have hDelSub : deletedPts ⊆ pts := Finset.image_subset_image (Finset.subset_univ deleted)
      have hDelPtsCard : deletedPts.card ≤ tol := Finset.card_image_le.trans hDelCard
      have hNonempty := hColorPts deletedPts hDelSub hDelPtsCard
      dsimp only [deletedPts] at hNonempty
      have hNonemptyImg :
          (⋂ part : Fin parts,
            convexHull ℝ
              ((shiftAlongAxis hDim base delta) ''
                {idx : Fin count | idx ∉ deleted ∧ color idx = part})).Nonempty := by
        simpa only [hSurvivingEq deleted] using hNonempty
      exact not_nonempty_iInter_convexHull_of_farkas hSepPerturbed hNonemptyImg

end TolerantTverberg
