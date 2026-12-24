import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentQuotientBasis
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Algebra.Module.FinitePresentation

/-! Flatness of a deformation over a principal socle extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {A B C F : Type} [CommRing A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup F] [Module A C] [Module A F]

theorem free [IsLocalRing A] [IsArtinianRing A] [Module.Flat A C] : Module.Free A C := by
  let m := IsLocalRing.maximalIdeal A
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have hn : IsNilpotent m := by
    rw [show m = (⊥ : Ideal A).jacobson from
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  let b := Module.Free.chooseBasis (A ⧸ m) ((A ⧸ m) ⊗[A] C)
  choose v hv using fun i => TensorProduct.mk_surjective A C (A ⧸ m)
    Ideal.Quotient.mk_surjective (b i)
  obtain ⟨a, _⟩ := NilpotentBasis.lift m hn v b hv
  exact Module.Free.of_basis a

variable (x : A)

private theorem kernel_tensor (u : F)
    (h : (1 : A ⧸ Ideal.span {x}) ⊗ₜ[A] u = 0) : ∃ v : F, x • v = u := by
  let I := Ideal.span ({x} : Set A)
  have hu : u ∈ I • (⊤ : Submodule A F) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have H := congrArg (TensorProduct.quotTensorEquivQuotSMul F I) h
    rw [← map_one (Ideal.Quotient.mk I), TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
      one_smul, map_zero] at H
    exact H
  refine Submodule.smul_induction_on hu ?_ ?_
  · intro r hr z _
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨a • z, by rw [smul_smul, ha]⟩
  · intro a b ha hb
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v + w, by rw [smul_add, hv, hw]⟩

variable [Module A B] [Module (A ⧸ Ideal.span {x}) B]
    [IsScalarTower A (A ⧸ Ideal.span {x}) B]

theorem free_cover [Module.Free (A ⧸ Ideal.span {x}) B]
    (p : C →ₗ[A] B) (hp : Function.Surjective p) :
    ∃ (ι : Type) (f : (ι →₀ A) →ₗ[A] C), Function.Surjective (p.comp f) ∧
      ∀ u, p (f u) = 0 → ∃ v, x • v = u := by
  let R := A ⧸ Ideal.span {x}
  let ι := Module.Free.ChooseBasisIndex R B
  let b := Module.Free.chooseBasis R B
  let e : Basis ι A (ι →₀ A) := Finsupp.basisSingleOne
  choose v hv using fun i => hp (b i)
  let f := e.constr A v
  let E := (e.baseChange R).equiv b (Equiv.refl _)
  have ha : LinearMap.liftBaseChange R (p.comp f) = E.toLinearMap := by
    apply (e.baseChange R).ext
    intro i
    change _ = ((e.baseChange R).equiv b (Equiv.refl _)) ((e.baseChange R) i)
    rw [Basis.equiv_apply, Basis.baseChange_apply, LinearMap.liftBaseChange_tmul,
      one_smul, LinearMap.comp_apply, show f (e i) = v i from e.constr_basis A v i, hv]
    rfl
  have he (z : ι →₀ A) : E (1 ⊗ₜ[A] z) = p (f z) := by
    change E.toLinearMap _ = _
    rw [← ha, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  refine ⟨ι, f, ?_, fun u hu => kernel_tensor x u (E.injective ?_)⟩
  · intro y
    obtain ⟨t, rfl⟩ := E.surjective y
    obtain ⟨z, rfl⟩ := TensorProduct.mk_surjective A (ι →₀ A) R Ideal.Quotient.mk_surjective t
    exact ⟨z, (he z).symm⟩
  · rw [he, hu, map_zero]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
