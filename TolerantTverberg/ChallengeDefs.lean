module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Shared Core Definitions for Universal Lower Bound for Tolerant Tverberg Numbers

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end TolerantTverberg
