import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalChartGround

/-! The actual affine relative line has an original principal frame at
each point, for both concrete smooth and nodal charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry
namespace ActualRelativeAffineCanonicalLine

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- Both original affine line modules are finite projective of rank one. -/
theorem coefficientModule_lineProperties (L : ActualRelativeAffineCanonicalLine R A) :
    Module.FinitePresentation A L.coefficientModule ∧
      Module.Projective A L.coefficientModule ∧
      (∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) L.coefficientModule p = 1) := by
  cases L with
  | smooth h => exact actualSmoothAffineKaehlerLine_properties h
  | @nodal C B _ _ _ _ _ _ _ c =>
    exact recoveredAffineLineOfCechUnit_lineProperties (actualEtaleNodeAdjunctionCechUnit (A := A) c)
      (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)

/-- Every actual point is contained in a principal open with an original
frame of the localized relative line module. -/
theorem exists_principalModuleFrameAt (L : ActualRelativeAffineCanonicalLine R A) (p : PrimeSpectrum A) :
    ∃ f : A, f ∉ p.asIdeal ∧ Nonempty
      (LocalizedModule.Away f L.coefficientModule ≃ₗ[Localization.Away f] Localization.Away f) := by
  obtain ⟨hfp, hp, hr⟩ := L.coefficientModule_lineProperties
  let := hfp
  let := hp
  exact affineRankOneModule_hasPrincipalFrame (R := CommRingCat.of A) L.coefficientModule p (hr p)

/-- The principal frame is an actual frame of the coefficient module of
its exact affine restriction. -/
def principalAffineRestrictionFrame (L : ActualRelativeAffineCanonicalLine R A) (f : A)
    (e : LocalizedModule.Away f L.coefficientModule ≃ₗ[Localization.Away f] Localization.Away f) :
    Localization.Away f ≃ₗ[Localization.Away f]
      (L.affineRestriction (T := Localization.Away f)).coefficientModule :=
  e.symm ≪≫ₗ LocalizedModule.equivTensorProduct (.powers f) L.coefficientModule ≪≫ₗ
    (L.affineRestrictionIso (T := Localization.Away f)).val

/-- A chosen actual frame restricts to a frame on the same affine
coefficient restriction. -/
def affineRestrictionFrame {T : Type} [CommRing T] [Algebra A T] [Algebra R T]
    [IsScalarTower R A T] [Algebra.Etale A T]
    (L : ActualRelativeAffineCanonicalLine R A) (e : A ≃ₗ[A] L.coefficientModule) :
    T ≃ₗ[T] (L.affineRestriction (T := T)).coefficientModule :=
  (TensorProduct.AlgebraTensorModule.rid A T T).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e ≪≫ₗ
    (L.affineRestrictionIso (T := T)).val

end ActualRelativeAffineCanonicalLine

namespace MarkedCurves.ActualRelativeCanonicalAffineChart

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {x : X}

/-- Around the specified original point, the actual affine chart has
a principal open framed by one generator of the actual relative line. -/
theorem exists_originalPrincipalOpenFrame (L : ActualRelativeCanonicalAffineChart p x) :
    ∃ (f : L.ring) (z : Spec L.ring), L.toOriginal z = x ∧ f ∉ z.asIdeal ∧
      let V := PrimeSpectrum.basicOpen f
      Nonempty (L.line.restrict (Scheme.Opens.ι (X := Spec L.ring) V) ≅
        SheafOfModules.unit (Scheme.Opens.toScheme (X := Spec L.ring) V).ringCatSheaf) := by
  let := L.groundAlgebra
  obtain ⟨z, hz⟩ := L.original_point
  obtain ⟨f, hf, ⟨e⟩⟩ := L.groundedLine.exists_principalModuleFrameAt z
  refine ⟨f, z, hz, hf, ⟨?_⟩⟩
  rw [← L.groundedLine_sheaf]
  exact affineTilde_principalFrame L.groundedLine.coefficientModule f e

end MarkedCurves.ActualRelativeCanonicalAffineChart
end WP.AlgebraicGeometry
