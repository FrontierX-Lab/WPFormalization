import Mathlib.RingTheory.Etale.Kaehler

/-! Differentials from the original affine ground determine all
linear maps out of a genuine étale extension's relative differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]

set_option maxHeartbeats 1250000 in
-- Use the literal Kähler scalar extension to reduce to the universal original derivation.
/-- Linear maps from actual étale relative differentials are equal
when they agree on all differentials of actual source coefficients. -/
theorem actualEtaleDifferentialMap_eq_of_ground_D
    {M : Type} [AddCommGroup M] [Module B M] (f g : Ω[B⁄K] →ₗ[B] M)
    (h : ∀ a : A, f (D K B (algebraMap A B a)) = g (D K B (algebraMap A B a))) : f = g := by
  let _ : Module A M := Module.compHom M (algebraMap A B)
  let _ : Module K M := Module.compHom M ((algebraMap A B).comp (algebraMap K A))
  let _ : IsScalarTower K A M := ⟨fun k a m ↦ by
    rw [show k • a = algebraMap K A k * a from Algebra.smul_def k a]
    change algebraMap A B (algebraMap K A k * a) • m =
      algebraMap A B (algebraMap K A k) • (algebraMap A B a • m)
    rw [map_mul, mul_smul]⟩
  let _ : IsScalarTower A B M := ⟨fun a b m ↦ by
    rw [show a • b = algebraMap A B a * b from Algebra.smul_def a b, mul_smul]
    rfl⟩
  let m := KaehlerDifferential.map K K A B
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B
  have hm : (f.restrictScalars A).comp m = (g.restrictScalars A).comp m := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change f (m (D K A a)) = g (m (D K A a))
    rw [show m (D K A a) = D K B (algebraMap A B a) from KaehlerDifferential.map_D K K A B a]
    exact h a
  have hκ : f.comp κ.toLinearMap = g.comp κ.toLinearMap := by
    apply AlgebraTensorModule.ext
    intro b x
    change f (κ (b ⊗ₜ[A] x)) = g (κ (b ⊗ₜ[A] x))
    have hT : κ (b ⊗ₜ[A] x) = b • m x := KaehlerDifferential.mapBaseChange_tmul K A B b x
    rw [hT, map_smul, map_smul]
    exact congrArg (b • ·) (DFunLike.congr_fun hm x)
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := κ.surjective x
  exact DFunLike.congr_fun hκ w

end WP.AlgebraicGeometry.MarkedCurves
