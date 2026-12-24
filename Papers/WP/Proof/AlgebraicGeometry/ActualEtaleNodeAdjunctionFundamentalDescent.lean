import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechChartChange
import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelFrames

/-! The original relative fundamental differential is a section of the
actual descended node adjunction line on its affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]

private def relativeDifferentialMap : Ω[A⁄R] →ₗ[A] Ω[B⁄R] :=
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).toLinearMap.restrictScalars A).comp
    (TensorProduct.mk A B Ω[A⁄R] 1)

private theorem relativeDifferentialMap_D (a : A) :
    relativeDifferentialMap (KaehlerDifferential.D R A a) =
      KaehlerDifferential.D R B (algebraMap A B a) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  change e ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a) = _
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A B a).symm

variable (c : ActualAffineRelativeNodeChartMaps R C B)

private def differentialOnCover : Ω[A⁄R] →ₗ[A] B :=
  ((actualAffineNodeDifferentialFrame c).restrictScalars A).comp relativeDifferentialMap

local notation "P" => B ⊗[A] B
private abbrev left : B →ₐ[A] P := Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev right : B →ₐ[A] P := Algebra.TensorProduct.includeRight (R := A)

private theorem differentialOnCover_D (a : A) :
    differentialOnCover c (KaehlerDifferential.D R A a) =
      actualAffineNodeDifferentialFrame c (KaehlerDifferential.D R B (algebraMap A B a)) := by
  change actualAffineNodeDifferentialFrame c (relativeDifferentialMap (KaehlerDifferential.D R A a)) = _
  rw [relativeDifferentialMap_D]

private theorem differentialOnCover_D_agrees (a : A) :
    left (A := A) (differentialOnCover c (KaehlerDifferential.D R A a)) *
      (actualEtaleNodeAdjunctionCechUnit (A := A) c : P) =
        right (A := A) (differentialOnCover c (KaehlerDifferential.D R A a)) := by
  let : Algebra.Etale A P := actualEtaleAffineCechPair_etale A B
  let l : B →ₐ[A] P := left
  let r : B →ₐ[A] P := right
  let lR : B →ₐ[R] P := l.restrictScalars R
  let rR : B →ₐ[R] P := r.restrictScalars R
  let hl := actualEtaleAlgHom_of_etale l
  let hr := actualEtaleAlgHom_of_etale r
  let cL := c.refine lR hl
  let cR := c.refine rR hr
  let b := algebraMap A B a
  have hb : lR b = rR b := l.commutes a |>.trans (r.commutes a).symm
  have hL := actualAffineNodeDifferentialFrame_refine_D c lR hl b
  have hR := actualAffineNodeDifferentialFrame_refine_D c rR hr b
  have hChange := actualAffineNodeDifferentialFrame_changeFrame cL cR (KaehlerDifferential.D R P (lR b))
  change actualAffineNodeDifferentialFrame cR (KaehlerDifferential.D R P (lR b)) =
    (cL.frameUnit cR : P) * actualAffineNodeDifferentialFrame cL (KaehlerDifferential.D R P (lR b)) at hChange
  nth_rewrite 1 [hb] at hChange
  rw [hL, hR] at hChange
  rw [differentialOnCover_D]
  exact (hChange.trans (mul_comm _ _)).symm

/-- The actual fundamental differential coefficients lie in the
literal invariant kernel of their original pair transition. -/
def actualEtaleNodeAdjunctionFundamental_invariant :
    Ω[A⁄R] →ₗ[A] LinearMap.ker
      (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) c)) := by
  let u := actualEtaleNodeAdjunctionCechUnit (A := A) c
  have hz : (affineCechInvariantDifference u).comp (differentialOnCover c) = 0 := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change affineCechInvariantDifference u (differentialOnCover c (KaehlerDifferential.D R A a)) = 0
    exact sub_eq_zero.mpr (differentialOnCover_D_agrees c a)
  exact (differentialOnCover c).codRestrict (affineCechInvariantDifference u).ker fun x => by
    change ((affineCechInvariantDifference u).comp (differentialOnCover c)) x = 0
    rw [hz, LinearMap.zero_apply]

variable [Module.FaithfullyFlat A B] in
/-- The original fundamental differential is a map to the actual recovered
relative adjunction module over the same affine ground. -/
def actualEtaleNodeAdjunctionFundamental_descended :
    Ω[A⁄R] →ₗ[A] recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := A) c)
      (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c) :=
  (recoveredAffineLineOfCechUnit_invariantKernel (actualEtaleNodeAdjunctionCechUnit (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)).symm.toLinearMap.comp
      (actualEtaleNodeAdjunctionFundamental_invariant c)

variable {E : Type} [CommRing E]

/-- The actual same-cover frame comparison on literal node invariants. -/
def actualEtaleNodeAdjunctionInvariant_sameCover (d : ActualAffineRelativeNodeChartMaps R E B) :
    LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) c)) ≃ₗ[A]
      LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) d)) :=
  affineCechInvariantKernel_changeFrame _ _ (c.frameUnit d)
    (actualEtaleNodeAdjunctionCechUnit_chartChange (A := A) c d).symm

/-- The actual chart change carries the descended coefficients of the same
original fundamental differential. -/
theorem actualEtaleNodeAdjunctionInvariant_sameCover_fundamental
    (d : ActualAffineRelativeNodeChartMaps R E B) (ω : Ω[A⁄R]) :
    actualEtaleNodeAdjunctionInvariant_sameCover c d (actualEtaleNodeAdjunctionFundamental_invariant c ω) =
      actualEtaleNodeAdjunctionFundamental_invariant d ω := by
  apply Subtype.ext
  change differentialOnCover c ω * (c.frameUnit d : B) = differentialOnCover d ω
  let v := relativeDifferentialMap (B := B) ω
  change actualAffineNodeDifferentialFrame c v * (c.frameUnit d : B) =
    actualAffineNodeDifferentialFrame d v
  exact (mul_comm _ _).trans (actualAffineNodeDifferentialFrame_changeFrame c d v).symm

/-- Three actual nodal frame comparisons compose on the original invariant
line exactly as they do on their common native cover. -/
theorem actualEtaleNodeAdjunctionInvariant_sameCover_cocycle
    {F : Type} [CommRing F] (d : ActualAffineRelativeNodeChartMaps R E B)
    (e : ActualAffineRelativeNodeChartMaps R F B) :
    actualEtaleNodeAdjunctionInvariant_sameCover (A := A) c d ≪≫ₗ
      actualEtaleNodeAdjunctionInvariant_sameCover (A := A) d e =
        actualEtaleNodeAdjunctionInvariant_sameCover (A := A) c e := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change ((x : B) * (c.frameUnit d : B)) * (d.frameUnit e : B) =
    (x : B) * (c.frameUnit e : B)
  rw [mul_assoc, c.frameUnit_cocycle d e, Units.val_mul]

end WP.AlgebraicGeometry.UniversalSmoothing
