import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionAffineSections
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! The two actual restrictions and their difference give the affine
additive Mayer–Vietoris sequence of a schematic closed union. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (I J : X.IdealSheafData) (U : X.Opens)

private abbrev Part (I : X.IdealSheafData) := Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)
private abbrev left := I.subschemeι.app U
private abbrev right := J.subschemeι.app U
private abbrev leftOver := idealSheafClosedInclusion_app (le_sup_left : I ≤ I ⊔ J) U
private abbrev rightOver := idealSheafClosedInclusion_app (le_sup_right : J ≤ I ⊔ J) U

/-- Restrict original sections to both original closed parts of a union. -/
def actualClosedUnionSectionPair : Γ(X, U) →+ (Part U I × Part U J) :=
  (left I U).hom.toAddMonoidHom.prod (right J U).hom.toAddMonoidHom

/-- The actual difference of both restrictions to the schematic
intersection, with the additive group of the original sections. -/
def actualClosedUnionSectionDifference : (Part U I × Part U J) →+ Part U (I ⊔ J) :=
  (leftOver I J U).hom.toAddMonoidHom.comp (AddMonoidHom.fst _ _) -
    (rightOver I J U).hom.toAddMonoidHom.comp (AddMonoidHom.snd _ _)

/-- On an original affine open of a schematic closed union, the actual
section pair is injective and its image is the kernel of the actual,
surjective difference map. -/
theorem actualClosedUnionAffineSection_shortExact (hIJ : I ⊓ J = ⊥) (hU : IsAffineOpen U) :
    Function.Injective (actualClosedUnionSectionPair I J U) ∧
      Function.Exact (actualClosedUnionSectionPair I J U)
        (actualClosedUnionSectionDifference I J U) ∧
      Function.Surjective (actualClosedUnionSectionDifference I J U) := by
  let A : X.affineOpens := ⟨U, hU⟩
  have h := closedUnion_affineSections_isPullback I J hIJ A
  have hType := h.map (forget CommRingCat)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact Types.ext_of_isPullback hType (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · intro x
    constructor
    · intro hZero
      have hxy : leftOver I J U x.1 = rightOver I J U x.2 := sub_eq_zero.mp hZero
      obtain ⟨w, hw₁, hw₂⟩ := Types.exists_of_isPullback hType x.1 x.2 hxy
      exact ⟨w, Prod.ext hw₁ hw₂⟩
    · rintro ⟨y, rfl⟩
      apply sub_eq_zero.mpr
      exact ConcreteCategory.congr_hom h.w y
  · intro x
    obtain ⟨y, hy⟩ := (I ⊔ J).subschemeι_app_surjective A x
    refine ⟨(left I U y, 0), ?_⟩
    change leftOver I J U (left I U y) - rightOver I J U 0 = x
    rw [map_zero, sub_zero]
    exact (ConcreteCategory.congr_hom (subschemeι_app_inclusion le_sup_left U) y).trans hy

end WP.AlgebraicGeometry.MarkedCurves
