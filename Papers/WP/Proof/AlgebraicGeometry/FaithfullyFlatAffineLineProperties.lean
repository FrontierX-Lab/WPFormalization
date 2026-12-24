import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.LocallyFree

/-! Finitely presented rank-one coefficient modules are reflected by
faithfully flat scalar extension. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]

/-- The actual coefficient module is finitely presented when its flat
scalar extension is finitely presented. This uses the kernel of a finite
free presentation of the original module. -/
theorem affineModule_finitePresentation_of_faithfullyFlat
    [Module.FinitePresentation S (S ⊗[R] M)] : Module.FinitePresentation R M := by
  let := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (R := R) (M := M) S
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let i := (LinearMap.ker f).subtype
  let t := f.baseChange S
  have hs : Function.Surjective t := LinearMap.baseChange_surjective S hf
  have hp : (LinearMap.ker t).FG := Module.FinitePresentation.fg_ker t hs
  have hc : Function.Exact (i.baseChange S) t :=
    Module.Flat.lTensor_exact S f.exact_subtype_ker_map
  have hr := LinearMap.exact_iff.mp hc
  have hi : Function.Injective (i.baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  let e : S ⊗[R] ↥(LinearMap.ker f) ≃ₗ[S] ↥(LinearMap.ker t) :=
    (LinearEquiv.ofInjective (i.baseChange S) hi).trans (LinearEquiv.ofEq _ _ hr.symm)
  let : Module.Finite S ↥(LinearMap.ker t) := Module.Finite.of_fg hp
  let : Module.Finite S (S ⊗[R] ↥(LinearMap.ker f)) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let : Module.Finite R ↥(LinearMap.ker f) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  exact Module.finitePresentation_of_surjective f hf (Module.Finite.iff_fg.mp inferInstance)

/-- Faithfully flat reflection of the actual rank-one locally free
condition, retaining finite presentation and the stalk rank on the
original coefficient ring. -/
theorem affineModule_lineProperties_of_faithfullyFlat
    [Module.FinitePresentation S (S ⊗[R] M)] [Module.Flat S (S ⊗[R] M)]
    (h : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] M) q = 1) :
    Module.FinitePresentation R M ∧ Module.Projective R M ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = 1) := by
  let := affineModule_finitePresentation_of_faithfullyFlat (R := R) (S := S) (M := M)
  let := Module.Flat.of_flat_tensorProduct (R := R) (M := M) S
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S) p
  exact (Module.rankAtStalk_baseChange (M := M) q).symm.trans (h q)

end WP.AlgebraicGeometry
