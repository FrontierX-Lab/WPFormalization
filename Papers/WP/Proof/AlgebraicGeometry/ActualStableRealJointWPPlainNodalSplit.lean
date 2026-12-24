import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainSplitIndex
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainLeaf

/-! Split the smooth unmarked part into its punctured normalization components. -/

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
attribute [local instance] PlainPiece.smooth

theorem leaf_covers {j : J₀} (x : Plain C) (p : Point ((N) j)) (hp : p ≫ (ν j) = x.val) :
    ∃ y : (L j).Core, (L j).project y = x := by
  have hg : p ≫ (ν j) ≫ (q) = 𝟙 _ := by rw [← Category.assoc,hp]; exact x.property.1
  have hm : p ∉ originalNormalizedSpecialPoints (q) e C.prestable.marks j := by
    rw [special_iff (q) (P₀).nodal e C.prestable.marks j p hg,hp]
    exact not_not_intro x.property.2
  let y : Surface (L j).stable (L j).model := ⟨p,by
    rw [← (L j).ground]
    exact hg⟩
  refine ⟨⟨y,?_⟩,Subtype.ext hp⟩
  rintro ⟨i,hi⟩
  have he : (labelEquiv C e j i).val = p := congrArg Surface.point hi
  exact hm (he ▸ (labelEquiv C e j i).property)

theorem leaf_injective (j : J₀) : Function.Injective (L j).project := by
  intro x y he
  apply Subtype.ext
  apply Surface.ext
  exact normalized_inj (q) (P₀).nodal e (j := j) x.val.point y.val.point
    ((L j).project x).property.2.1 (congrArg Subtype.val he)

def split : PlainSplit C m where
  piece := leaf hr C e h
  index := componentOf C e
  label j x := component_eq C e _ (j := j) x.val.point rfl
  cover x := by
    obtain ⟨p,hp⟩ := component_has_lift C e x
    exact leaf_covers hr C e h x p hp
  inj := leaf_injective hr C e h
  localIndex := component_local C e
  lift j a z ha := component_plot C e j (fun w => (L j).project (a w))
    (fun w => (a w).val.point) (fun _ => rfl) z ha

end NodalPieces

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
