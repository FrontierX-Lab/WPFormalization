import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedFlatReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineProper

/-! Properness and local finite presentation of the global contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

/-- The actual global projection after forgetting the last marking is proper. -/
theorem actualForgetOnlyMarkCanonicalGlued_proper : IsProper (q s F h) := by
  apply actualForgetOnlyMarkCanonicalGlued_of_affine s F h (P := @IsProper)
  intro i
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  exact actualForgetOnlyMarkCanonicalAffine_proper (stableFamilyAffineOpen F i)
    (actualStableCanonicalFiniteFrames_arbitraryBase (stableFamilyAffineOpen F i)) h

/-- The glued projection is locally of finite presentation over the original base. -/
theorem actualForgetOnlyMarkCanonicalGlued_lfp : LocallyOfFinitePresentation (q s F h) := by
  let _ : IsProper (q s F h) := actualForgetOnlyMarkCanonicalGlued_proper s F h
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
