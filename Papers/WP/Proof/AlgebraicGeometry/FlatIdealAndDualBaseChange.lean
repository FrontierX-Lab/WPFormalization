import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-! Flat restriction of an actual ideal and the dual of its finite presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

private def intoScalarRing : S ⊗[R] I →ₗ[S] S :=
  (AlgebraTensorModule.rid R S S).toLinearMap.comp (AlgebraTensorModule.lTensor S S I.subtype)

private theorem intoScalarRing_tmul (s : S) (z : I) :
    intoScalarRing (S := S) I (s ⊗ₜ[R] z) = algebraMap R S z.val * s :=
  Algebra.smul_def z.val s

private theorem intoScalarRing_range :
    LinearMap.range (intoScalarRing (S := S) I) = (I.map (algebraMap R S) : Submodule S S) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul s z =>
      rw [intoScalarRing_tmul, mul_comm]
      exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem (algebraMap R S) z.property)
    | add z t hz ht => rw [map_add]; exact Submodule.add_mem _ hz ht
  · change I.map (algebraMap R S) ≤ (LinearMap.range (intoScalarRing (S := S) I) : Ideal S)
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact ⟨(1 : S) ⊗ₜ[R] (⟨r, hr⟩ : I), by rw [intoScalarRing_tmul, mul_one]⟩

/-- The actual extension of an ideal along a flat map is its module scalar extension. -/
def flatIdealBaseChange [Module.Flat R S] : S ⊗[R] I ≃ₗ[S] I.map (algebraMap R S) := by
  have hi : Function.Injective (AlgebraTensorModule.lTensor S S I.subtype) := by
    change Function.Injective (I.subtype.lTensor S)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype
  have hInj : Function.Injective (intoScalarRing (S := S) I) :=
    (AlgebraTensorModule.rid R S S).injective.comp hi
  exact (LinearEquiv.ofInjective (intoScalarRing (S := S) I) hInj).trans
    (LinearEquiv.ofEq _ _ (intoScalarRing_range I))

theorem flatIdealBaseChange_tmul [Module.Flat R S] (s : S) (z : I) :
    (flatIdealBaseChange I (s ⊗ₜ[R] z) : S) = algebraMap R S z.val * s :=
  intoScalarRing_tmul I s z

/-- The dual of a finitely presented actual ideal commutes with flat extension of coefficients. -/
def flatIdealDualBaseChange [Module.Flat R S] [Module.FinitePresentation R I] :
    S ⊗[R] Module.Dual R I ≃ₗ[S] Module.Dual S (I.map (algebraMap R S)) :=
  (Module.FinitePresentation.isBaseChange_map R I R S).equiv ≪≫ₗ
    (LinearEquiv.congrLeft (S ⊗[R] R) S (flatIdealBaseChange I)) ≪≫ₗ
    (LinearEquiv.congrRight (M := ↥(I.map (algebraMap R S))) (AlgebraTensorModule.rid R S S))

/-- The extended functional evaluates by the original pairing and coefficient map. -/
theorem flatIdealDualBaseChange_tmul [Module.Flat R S] [Module.FinitePresentation R I]
    (s : S) (l : Module.Dual R I) (z : I) :
    flatIdealDualBaseChange I (s ⊗ₜ[R] l) (flatIdealBaseChange I ((1 : S) ⊗ₜ[R] z)) =
      s * algebraMap R S (l z) := by
  let h := Module.FinitePresentation.isBaseChange_map R I R S
  let e := flatIdealBaseChange (S := S) I
  change AlgebraTensorModule.rid R S S
    (h.equiv (s ⊗ₜ[R] l) (e.symm (e ((1 : S) ⊗ₜ[R] z)))) = _
  rw [e.symm_apply_apply, h.equiv_tmul, LinearMap.smul_apply, map_smul]
  change s * AlgebraTensorModule.rid R S S (LinearMap.baseChange S l ((1 : S) ⊗ₜ[R] z)) = _
  rw [LinearMap.baseChange_tmul]
  simp [Algebra.smul_def]

end WP.AlgebraicGeometry
