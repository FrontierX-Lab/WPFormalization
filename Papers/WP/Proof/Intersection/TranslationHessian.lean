import Papers.WP.Proof.Intersection.TranslationZeroJet

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- Translation lowers either positive Hessian index. The integration constant
is proved by evaluating the explicitly constructed polynomial at the zero jet. -/
theorem tauOmega_translation_succ_succ (m n : ℕ) :
    evolution 1 (tauOmega (m+1) (n+1)) =
      tauOmega m (n+1) + tauOmega (m+1) n := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dx_eq_zero_of_eval_zero
  · rw [map_sub, map_add, dx_evolution_commute, dx_tauOmega,
      translation_kdv_apply, lenardDensity_translation, loweredFlow,
      dx_tauOmega, dx_tauOmega]
    abel
  · change zeroJetEval (evolution 1 (tauOmega (m+1) (n+1)) -
      (tauOmega m (n+1) + tauOmega (m+1) n)) = 0
    rw [map_sub, map_add, zeroJetEval_translation_tauOmega _ _ (by omega),
      zeroJetEval_tauOmega, zeroJetEval_tauOmega]
    ring

theorem tauOmega_translation (m n : ℕ) :
    evolution 1 (tauOmega m n) =
      (if m = 0 then 0 else tauOmega (m-1) n) +
      (if n = 0 then 0 else tauOmega m (n-1)) +
      (if m = 0 ∧ n = 0 then 1 else 0) := by
  cases m with
  | zero =>
    cases n with
    | zero => simp [tauOmega_zero_left, lenardDensity_one]
    | succ n => simp [tauOmega_zero_left, lenardDensity_translation]
  | succ m =>
    cases n with
    | zero => simp [tauOmega_zero_right, lenardDensity_translation]
    | succ n => simpa using tauOmega_translation_succ_succ m n

/-- The full tau Hessian satisfies the exact string relation, including the
exceptional constant for its `(0,0)` entry. -/
theorem formalTauHessian_string (m n : ℕ) :
    MvPowerSeries.pderiv 0 (formalTauHessian m n) =
      shiftedEntry (fun k => formalTauHessian k n) m +
      shiftedEntry (fun k => formalTauHessian m k) n +
      (if m = 0 ∧ n = 0 then 1 else 0) +
      shiftedTimes (fun k => MvPowerSeries.pderiv k (formalTauHessian m n)) := by
  have h := formalEvolution_string (tauOmega m n)
  rw [tauOmega_translation] at h
  simp only [formalEvolution_add, formalEvolutionHom_apply, formalTauHessian,
    shiftedEntry] at *
  split_ifs at * <;> simp_all [formalEvolution_zero, formalEvolution_one]

end WP.Analysis.DifferentialPolynomials
