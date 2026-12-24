import Mathlib

namespace WP.V5.Spectral.CoefficientComposite
open Real

theorem exists_moment_constant (C K:ℕ)(L B:ℝ) :
    ∃c:ℕ,2 ≤ c ∧ C+2 ≤ c ∧ C*K+2 ≤ c ∧ B ≤ (c:ℝ) ∧ exp (3*L) ≤ (c:ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (max (max B (exp (3*L))) ((C*K+C+8:ℕ):ℝ))
  have hN : C*K+C+8 ≤ c := by exact_mod_cast (le_max_right _ _).trans hc.le
  refine ⟨c,by omega,by omega,by omega,?_,?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hc.le
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hc.le
end WP.V5.Spectral.CoefficientComposite
