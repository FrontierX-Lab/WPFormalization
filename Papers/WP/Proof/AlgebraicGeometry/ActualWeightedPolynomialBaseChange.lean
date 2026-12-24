import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The same weighted homogeneous coordinates persist under arbitrary change of coefficients. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type*} (w : ι → ℕ)

/-- Changing only the coefficients preserves the same weighted homogeneous polynomial. -/
theorem actualWeightedPolynomial_map_mem {n : ℕ} {p : MvPolynomial ι R}
    (hp : p ∈ weightedHomogeneousSubmodule R w n) :
    MvPolynomial.map (algebraMap R S) p ∈ weightedHomogeneousSubmodule S w n := by
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢
  intro a ha
  apply hp
  intro h
  exact ha (by rw [coeff_map, h, map_zero])

/-- Every original homogeneous piece after scalar extension is the
literal weighted homogeneous submodule over the new coefficient ring. -/
theorem actualWeightedPolynomialBaseChange_mem_iff (n : ℕ)
    (x : S ⊗[R] MvPolynomial ι R) :
    MvPolynomial.algebraTensorAlgEquiv R S x ∈ weightedHomogeneousSubmodule S w n ↔
      x ∈ (weightedHomogeneousSubmodule R w n).baseChange S := by
  classical
  let U := weightedHomogeneousSubmodule R w n
  let V := weightedHomogeneousSubmodule S w n
  let B := MvPolynomial.algebraTensorAlgEquiv (σ := ι) R S
  change B x ∈ V ↔ x ∈ U.baseChange S
  constructor
  · intro hx
    let p := B x
    have hp : p.IsWeightedHomogeneous w n := hx
    have h : B.symm p ∈ U.baseChange S := by
      rw [p.as_sum, map_sum]
      apply Submodule.sum_mem
      intro m hm
      rw [MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
      apply Submodule.tmul_mem_baseChange_of_mem
      exact isWeightedHomogeneous_monomial w m 1 (hp (Finsupp.mem_support_iff.mp hm))
    simpa only [p, B.symm_apply_apply] using h
  · intro hx
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      change MvPolynomial.algebraTensorAlgEquiv R S (1 ⊗ₜ[R] p) ∈ V
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
      exact actualWeightedPolynomial_map_mem R S w hp
    | zero => rw [map_zero]; exact V.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact V.smul_mem c ha

end WP.AlgebraicGeometry.MarkedCurves
