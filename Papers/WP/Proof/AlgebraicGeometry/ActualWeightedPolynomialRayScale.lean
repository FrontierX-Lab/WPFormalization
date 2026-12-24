import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Scaling every original homogeneous coordinate acts by the literal homogeneous power. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- An actual polynomial of weight `k • d` in equal positive coordinate weights
scales by the `k`-th power of the common scalar. -/
theorem actualWeightedPolynomial_aeval_scale {d : ℕ} (hd : 0 < d) (k : ℕ)
    (v : ι → S) (c : S) {p : MvPolynomial ι R}
    (hp : p ∈ weightedHomogeneousSubmodule R (fun _ => d) (k • d)) :
    aeval (fun i => c * v i) p = c ^ k * aeval v p := by
  classical
  have he : p.IsWeightedHomogeneous (fun _ => d) (k • d) := hp
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h := he (Finsupp.mem_support_iff.mp hm)
  have hDegree : (∑ i ∈ m.support, m i) = k := by
    apply mul_right_cancel₀ (Nat.ne_of_gt hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_mul] using h
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegree]
  ac_rfl

end WP.AlgebraicGeometry.MarkedCurves
