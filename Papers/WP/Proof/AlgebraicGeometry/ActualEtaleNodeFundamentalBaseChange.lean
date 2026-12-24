import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionFundamentalDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechBaseChange

/-! Scalar restriction of the original relative fundamental differential
agrees with the actual base change of the descended node line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra A B] [Algebra A T] [Algebra R B] [Algebra R T]
  [IsScalarTower R A B] [IsScalarTower R A T] [Algebra.Etale A B] [Algebra.Etale A T]

local notation "Bₜ" => T ⊗[A] B

variable (c : ActualAffineRelativeNodeChartMaps R C B)

private abbrev cT := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c
private abbrev inv := LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) c))
private abbrev invT :=
  LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := T) (cT (A := A) (T := T) c)))

/-- Flat restriction of the literal node invariants uses the same
relative node diagram on the base-changed cover. -/
def actualEtaleNodeAdjunctionInvariant_baseChange : T ⊗[A] inv (A := A) c ≃ₗ[T] invT (A := A) (T := T) c := by
  let : Module.Flat A T := inferInstance
  exact affineCechInvariantKernel_flatChange T (actualEtaleNodeAdjunctionCechUnit (A := A) c) ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg (fun u => LinearMap.ker (affineCechInvariantDifference u))
      (actualEtaleNodeAdjunctionCechUnit_baseChange (A := A) (T := T) c))

/-- The exact scalar restriction acts on an original invariant section
by the literal pure tensor. -/
theorem actualEtaleNodeAdjunctionInvariant_baseChange_tmul (t : T) (v : inv (A := A) c) :
    (actualEtaleNodeAdjunctionInvariant_baseChange c (t ⊗ₜ[A] v) : Bₜ) = t ⊗ₜ[A] (v : B) := rfl

/-- The invariant base-change map sends the original fundamental
differential to the original differential on the new affine ground. -/
theorem actualEtaleNodeAdjunctionInvariant_baseChange_fundamental (ω : Ω[A⁄R]) :
    actualEtaleNodeAdjunctionInvariant_baseChange c
      ((1 : T) ⊗ₜ[A] actualEtaleNodeAdjunctionFundamental_invariant c ω) =
        actualEtaleNodeAdjunctionFundamental_invariant (A := T) (cT (A := A) (T := T) c)
          ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T) ((1 : T) ⊗ₜ[A] ω)) := by
  let e := actualEtaleNodeAdjunctionInvariant_baseChange (A := A) (T := T) c
  let d := cT (A := A) (T := T) c
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T
  let lhs := ((e.toLinearMap.restrictScalars A).comp
    (TensorProduct.mk A T (inv (A := A) c) 1)).comp
      (actualEtaleNodeAdjunctionFundamental_invariant (A := A) c)
  let rhs := (((actualEtaleNodeAdjunctionFundamental_invariant (A := T) d).comp
    κ.toLinearMap).restrictScalars A).comp (TensorProduct.mk A T Ω[A⁄R] 1)
  have h : lhs = rhs := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change (e ((1 : T) ⊗ₜ[A] actualEtaleNodeAdjunctionFundamental_invariant c (KaehlerDifferential.D R A a)) :
      Bₜ) = (actualEtaleNodeAdjunctionFundamental_invariant (A := T) d
        (κ ((1 : T) ⊗ₜ[A] KaehlerDifferential.D R A a)) : Bₜ)
    rw [actualEtaleNodeAdjunctionInvariant_baseChange_tmul]
    have hk : κ ((1 : T) ⊗ₜ[A] KaehlerDifferential.D R A a) = KaehlerDifferential.D R T (algebraMap A T a) := by
      apply κ.symm.injective
      rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    rw [hk]
    change (1 : T) ⊗ₜ[A] actualAffineNodeDifferentialFrame c
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B)
        ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a)) =
      actualAffineNodeDifferentialFrame d ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R T Bₜ)
        ((1 : Bₜ) ⊗ₜ[T] KaehlerDifferential.D R T (algebraMap A T a)))
    have hD {Q S : Type} [CommRing Q] [CommRing S] [Algebra Q S] [Algebra R Q] [Algebra R S]
        [IsScalarTower R Q S] [Algebra.Etale Q S] (x : Q) :
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Q S)
          ((1 : S) ⊗ₜ[Q] KaehlerDifferential.D R Q x) = KaehlerDifferential.D R S (algebraMap Q S x) := by
      apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Q S).symm.injective
      rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    rw [hD, hD]
    let f : B →ₐ[A] Bₜ := Algebra.TensorProduct.includeRight (R := A)
    let : Algebra.Etale A Bₜ := Algebra.Etale.comp A T Bₜ
    let fR := f.restrictScalars R
    have hf : fR.toRingHom.Etale := actualEtaleAlgHom_of_etale f
    have h₀ : algebraMap T Bₜ (algebraMap A T a) = f (algebraMap A B a) :=
      (IsScalarTower.algebraMap_apply A T Bₜ a).symm.trans (f.commutes a).symm
    rw [h₀]
    exact (actualAffineNodeDifferentialFrame_refine_D c fR hf (algebraMap A B a)).symm
  exact DFunLike.congr_fun h ω

end WP.AlgebraicGeometry.UniversalSmoothing
