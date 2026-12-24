import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.KernelSums

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.HigherOrder WP.HigherOrder.V5 PowerSeries

theorem merger_joint_shift_bound (f g : PowerSeries ℂ) (F G : WP.HigherOrder.Series)
    (S : ℝ) (n N : ℕ) (hn : n+1 ≤ N) (hNS : (N : ℝ) ≤ S)
    (hF : ∀ i, 0 ≤ PowerSeries.coeff i F) (hG : ∀ i, 0 ≤ PowerSeries.coeff i G)
    (hf : ∀ i ≤ n, ‖PowerSeries.coeff i f‖ ≤ S^(2*i)*PowerSeries.coeff i F)
    (hg : ∀ i ≤ n, ‖PowerSeries.coeff i g‖ ≤ S^(2*i)*PowerSeries.coeff i G) :
    ‖PowerSeries.coeff n (((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*
      (ComplexCanonical.complexityShift 1 f*ComplexCanonical.complexityShift 1 g))‖ ≤
      S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*(F*G)) := by
  let fs : Fin 2 → PowerSeries ℂ := ![f,g]
  let Fs : Fin 2 → WP.HigherOrder.Series := ![F,G]
  let cs : Fin 2 → ℂ := ![1,1]
  let ds : Fin 2 → ℕ := ![1,0]
  have hb := shifted_product_polynomial_weight_bound Finset.univ fs Fs cs ds 1 S n N
    (by norm_num) (by exact_mod_cast (show 1≤N by omega)) hNS
    (by simpa [ds, Fin.sum_univ_succ, Nat.add_comm] using hn)
    (by intro i hi; fin_cases i <;> norm_num [cs])
    (by intro i hi k; fin_cases i; exact hF k; exact hG k)
    (by intro i hi k hk; fin_cases i; exact hf k hk; exact hg k hk)
  simpa [fs, Fs, cs, ds, Fin.prod_univ_succ, mul_assoc, mul_comm, mul_left_comm] using hb

theorem handle_joint_shift_bound (f g h : PowerSeries ℂ) (F G H : WP.HigherOrder.Series)
    (S : ℝ) (n N : ℕ) (hn : n+1 ≤ N) (hNS : (N : ℝ) ≤ S)
    (hF : ∀ i, 0 ≤ PowerSeries.coeff i F) (hG : ∀ i, 0 ≤ PowerSeries.coeff i G)
    (hH : ∀ i, 0 ≤ PowerSeries.coeff i H)
    (hf : ∀ i ≤ n, ‖PowerSeries.coeff i f‖ ≤ S^(2*i)*PowerSeries.coeff i F)
    (hg : ∀ i ≤ n, ‖PowerSeries.coeff i g‖ ≤ S^(2*i)*PowerSeries.coeff i G)
    (hh : ∀ i ≤ n, ‖PowerSeries.coeff i h‖ ≤ S^(2*i)*PowerSeries.coeff i H) :
    ‖PowerSeries.coeff n (((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*
      (ComplexCanonical.complexityShift 1 f*g*ComplexCanonical.complexityShift 1 h))‖ ≤
      S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*(F*G*H)) := by
  let fs : Fin 3 → PowerSeries ℂ := ![f,g,h]
  let Fs : Fin 3 → WP.HigherOrder.Series := ![F,G,H]
  let cs : Fin 3 → ℂ := ![1,0,1]
  let ds : Fin 3 → ℕ := ![1,0,0]
  have hb := shifted_product_polynomial_weight_bound Finset.univ fs Fs cs ds 1 S n N
    (by norm_num) (by exact_mod_cast (show 1≤N by omega)) hNS
    (by simpa [ds, Fin.sum_univ_succ, Nat.add_comm] using hn)
    (by intro i hi; fin_cases i <;> norm_num [cs])
    (by intro i hi k; fin_cases i; exact hF k; exact hG k; exact hH k)
    (by intro i hi k hk; fin_cases i; exact hf k hk; exact hg k hk; exact hh k hk)
  simpa [fs, Fs, cs, ds, Fin.prod_univ_succ, complex_shift_zero,
    mul_assoc, mul_comm, mul_left_comm] using hb

end WP.V5.PolynomialCertificate.Completion
