import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainLeaf

/-! The marked points and map of each normalization component agree with the chosen model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter TopologicalSpace
open scoped Topology
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Deligne.Split

namespace NodalPieces

variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : Physical.Object g n)
variable [IsReduced C.prestable.curve] [IsNoetherian C.prestable.curve]
    [IsProper C.prestable.projection] [PreconnectedSpace C.prestable.curve]
    [Finite (MarkedFamilyIso C.prestable.projection C.prestable.projection
      C.prestable.marks C.prestable.marks)]
    {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent C.prestable.curve)
    (h : ∃ x, ¬ SmoothAt C.prestable.projection x)

local notation "q" => C.prestable.projection
local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "J₀" => Fin (m + 1)
local notation "P₀" => stable_fibre C

local notation "L" j:max => leaf hr C e h j

theorem leaf_mark (j : J₀) (i : Fin (L j).marks) :
    (L j).model.prestable.marks i = (labelEquiv C e j i).val := rfl

theorem leaf_arrow (j : J₀) : (L j).arrow = (ν j) := rfl

theorem leaf_label (j : J₀) (p : Point ((N) j))
    (hp : p ∈ originalNormalizedSpecialPoints (q) e C.prestable.marks j) :
    ∃ i, (L j).model.prestable.marks i = p := by
  obtain ⟨i,hi⟩ := (labelEquiv C e j).surjective ⟨p,hp⟩
  exact ⟨i,(leaf_mark hr C e h j i).trans (congrArg Subtype.val hi)⟩

theorem leaf_mark_image (j : J₀) (i : Fin (L j).marks) :
    (L j).model.prestable.marks i ≫ (L j).arrow = (labelEquiv C e j i).val ≫ (ν j) := by
  rw [leaf_mark,leaf_arrow]

end NodalPieces

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
