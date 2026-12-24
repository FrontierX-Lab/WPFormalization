import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.External.ShortSupportingPieceGeometry
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

/-! A genuine axis-containment theorem for the actual PSL action. The raw
SL preimage is used ONLY as an acting subgroup in a theorem requiring no
freeness or discreteness. In particular no free SL lift is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreCover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.ShortSupportingPieceGeometry

/-- Every actual hyperbolic axis lies in each nonempty invariant closed
geodesically convex subset. No primitive/root or cocompactness hypothesis. -/
theorem axisSet_subset_invariant_convex (H : Subgroup PSL2) (C : Set ℍ)
    (hc : IsClosed C) (hconv : geodesicallyConvex C) (hne : C.Nonempty)
    (hinv : ∀ g : H, ∀ z ∈ C, (g : PSL2) • z ∈ C)
    (g : PSL2) (hg : g ∈ H) (hax : IsAxial g) : axisSet g ⊆ C := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hA : 2 < |Matrix.trace A.val| := (isAxial_mk_iff A).mp hax
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  let D : Subgroup SL(2, ℝ) := H.comap q
  have hAD : A ∈ D := hg
  have hi : WP.Geometry.HyperbolicModel.ConvexDomain.Invariant D C := by
    intro a z hz
    exact hinv ⟨q a.val, a.property⟩ z hz
  rw [axisSet_eq_range _
    (WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis A hA)
    (WP.Geometry.HyperbolicModel.Axial.Classification.isometry_hyperbolicAxis A hA)
    (WP.Geometry.HyperbolicModel.Axial.translationLength A)
    (WP.Geometry.HyperbolicModel.Axial.Classification.translationLength_pos A hA)
    (WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis_translates A hA)]
  rintro z ⟨t, rfl⟩
  exact WP.Geometry.HyperbolicModel.ConvexDomain.hyperbolicAxis_mem D C hi hc hconv hne
    ⟨A, hAD⟩ hA t

end WP.V5.Local.CoreCover
