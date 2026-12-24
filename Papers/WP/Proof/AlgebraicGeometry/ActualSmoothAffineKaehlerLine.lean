import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRelativeDimensionEquality
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRankOneSheaf

/-! On an actual affine smooth chart the canonical line is its ordinary
relative Kähler module, with its actual étale restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- The Kähler module of an original relative-one smooth affine chart
is finite projective and has rank one at every original prime. -/
theorem actualSmoothAffineKaehlerLine_properties
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Module.FinitePresentation A Ω[A⁄R] ∧ Module.Projective A Ω[A⁄R] ∧
      (∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Ω[A⁄R] p = 1) := by
  let : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A))) := h
  have hSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    SmoothOfRelativeDimension.smooth 1 _
  let : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSmooth)
  have hRank := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp h
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  rw [Module.rankAtStalk_eq]
  exact actualAffineSmoothDimension_residueRank 1 p hRank

/-- The smooth canonical sheaf uses the literal original relative differentials. -/
def actualSmoothAffineKaehlerLine : (Spec (CommRingCat.of A)).Modules :=
  tilde (R := CommRingCat.of A) (ModuleCat.of A Ω[A⁄R])

/-- The actual smooth canonical sheaf has Zariski line frames. -/
theorem actualSmoothAffineKaehlerLine_locallyFree
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    (actualSmoothAffineKaehlerLine (R := R) (A := A)).IsLocallyFree := by
  obtain ⟨hfp, hp, hr⟩ := actualSmoothAffineKaehlerLine_properties h
  let M : ModuleCat (CommRingCat.of A) := ModuleCat.of A Ω[A⁄R]
  let : Module.FinitePresentation A M := hfp
  let : Module.Projective A M := hp
  have hRank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p = 1 := hr
  exact affineTilde_rankOne_locallyFree M hRank

variable {T : Type} [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  [Algebra.FormallyEtale A T]

/-- Pullback through an actual affine étale refinement is the literal
relative Kähler module on that refinement. -/
def actualSmoothAffineKaehlerLine_etalePullback :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).obj
      (actualSmoothAffineKaehlerLine (R := R) (A := A)) ≅
        actualSmoothAffineKaehlerLine (R := R) (A := T) := by
  let a := CommRingCat.ofHom (algebraMap A T)
  let M := ModuleCat.of A Ω[A⁄R]
  let e : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of T Ω[T⁄R] :=
    eqToIso (affineCoefficientExtension_obj (S := T) M) ≪≫
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T).toModuleIso
  exact (MarkedCurves.affineAssociatedModuleBaseChangeIso a).app M ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso e

end WP.AlgebraicGeometry
