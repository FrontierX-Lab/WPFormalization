import Papers.WP.Proof.Intersection.ResolventTails
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Opposite prefixes of an antisymmetric finite interval have equal sums. -/
theorem sum_prefix_antisymmetric (f : ℕ → Jet) (m n : ℕ)
    (h : ∀ i ≤ m+n+1, f (m+n+1-i) = -f i) :
    ∑ i ∈ Finset.range (n+1), f i = ∑ i ∈ Finset.range (m+1), f i := by
  have hfull : ∑ i ∈ Finset.range (m+n+2), f i = 0 := by
    have hr := Finset.sum_range_reflect f (m+n+2)
    have hh : ∑ i ∈ Finset.range (m+n+2), f (m+n+2-1-i) =
        -(∑ i ∈ Finset.range (m+n+2), f i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simpa using h i (by omega)
    rw [hh] at hr
    have htwo : 2*(∑ i ∈ Finset.range (m+n+2), f i) = 0 := by
      linear_combination -hr
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have htail : ∑ i ∈ Finset.range (m+1), f (n+1+i) =
      -(∑ i ∈ Finset.range (m+1), f i) := by
    calc
      _ = -(∑ i ∈ Finset.range (m+1), f (m-i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hh := h (n+1+i) (by omega)
        have he : m+n+1-(n+1+i) = m-i := by omega
        rw [he] at hh
        linear_combination hh
      _ = _ := by
        rw [← Finset.sum_range_reflect f (m+1)]
        simp
  have he : m+n+2 = (n+1)+(m+1) := by omega
  rw [he, Finset.sum_range_add, htail] at hfull
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hfull)

/-- Tau symmetry for every pair of explicitly constructed resolvent coefficients. -/
theorem resolventCoefficient_tau_symmetry (m n : ℕ) :
    evolution (dx (resolventCoefficient m)) (resolventCoefficient n) =
      evolution (dx (resolventCoefficient n)) (resolventCoefficient m) := by
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      rw [resolventCoefficient_evolution, resolventCoefficient_evolution]
      let f : ℕ → Jet := fun i =>
        resolventCoefficient i * dx (resolventCoefficient (m+n+1-i)) -
          resolventCoefficient (m+n+1-i) * dx (resolventCoefficient i)
      have hleft : (∑ i ∈ Finset.range (n+1),
          (resolventCoefficient i * dx (resolventCoefficient (m+1+(n-i))) -
            resolventCoefficient (m+1+(n-i)) * dx (resolventCoefficient i))) =
          ∑ i ∈ Finset.range (n+1), f i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have he : m+1+(n-i) = m+n+1-i := by omega
        simp only [f, he]
      have hright : (∑ i ∈ Finset.range (m+1),
          (resolventCoefficient i * dx (resolventCoefficient (n+1+(m-i))) -
            resolventCoefficient (n+1+(m-i)) * dx (resolventCoefficient i))) =
          ∑ i ∈ Finset.range (m+1), f i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have he : n+1+(m-i) = m+n+1-i := by omega
        simp only [f, he]
      rw [hleft, hright]
      apply sum_prefix_antisymmetric
      intro i hi
      have he : m+n+1-(m+n+1-i) = i := by omega
      simp only [f, he]
      ring

/-- Every pair of unnormalized Lenard evolutionary derivations commutes. -/
theorem resolvent_flows_commutator (m n : ℕ) :
    ⁅evolution (dx (resolventCoefficient m)), evolution (dx (resolventCoefficient n))⁆ = 0 := by
  rw [evolution_commutator]
  have h : evolution (dx (resolventCoefficient m)) (dx (resolventCoefficient n)) =
      evolution (dx (resolventCoefficient n)) (dx (resolventCoefficient m)) := by
    rw [← dx_evolution_commute, ← dx_evolution_commute,
      resolventCoefficient_tau_symmetry]
  rw [h, sub_self, evolution_zero]

end WP.Analysis.DifferentialPolynomials
