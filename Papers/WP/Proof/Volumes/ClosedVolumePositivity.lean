import Papers.WP.Proof.External.ClosedKappaPositivity
import Papers.WP.Proof.Tight.ConnectedPoissonPhi
import Papers.WP.Proof.Volumes.VolumeRatiosEndpoints

/-! The closed numerical volume and the literal unmarked cusp generating
function are positive in every stable closed genus. The only new external root
is the separately sourced classical finite κ₁ intersection above. -/

noncomputable section
namespace WP.V5.Stage1.ShortTight
open Set

lemma closed_kappa_sum_eq_normalized_volume (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    WP.volumeModel P g 0 / (2 * Real.pi ^ 2) ^ WP.dimension g 0 =
      WP.External.kappaPsiSum P g [] := by
  have h := WP.mixed_transform P g [] (by unfold WP.Stable; omega) (by simp)
  simpa only [WP.volumeModel, List.replicate_zero, List.sum_nil, pow_zero, one_mul,
    WP.deficit, List.length_nil, Nat.sub_zero, List.map_nil, List.prod_nil,
    WP.External.kappaPsiSum, List.nil_append] using h

lemma volumeModel_closed_pos (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    0 < WP.volumeModel P g 0 := by
  have h := ClassicalClosedKappa.closed_kappa_descendant_sum_pos P g hg
  rw [← closed_kappa_sum_eq_normalized_volume P g hg] at h
  have hs : 0 < (2 * Real.pi ^ 2) ^ WP.dimension g 0 := by positivity
  simpa only [zero_mul] using (lt_div_iff₀ hs).mp h

lemma unmarked_origin_pos (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    0 < WP.markedF P g 0 0 := by
  have h := WP.marked_realCoeff_volume P g 0 0
  simp only [iteratedDeriv_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one,
    mul_one] at h
  have hp : 0 < WP.realCoeff (WP.Phi P g) 0 := by
    rw [h]
    exact div_pos (volumeModel_closed_pos P g hg) (by positivity)
  simpa only [WP.realCoeff, WP.coeff, WP.markedF, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, Complex.zero_re, Complex.div_re,
    Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, one_pow,
    Complex.ofReal_zero] using hp

lemma unmarked_cusp_positive (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) WP.xCritical) :
    0 < WP.markedF P g 0 x := by
  have hc := WP.TightConnected.connected_phi_nonnegative_coefficients P g hg
    (unmarked_origin_pos P g hg)
  have hsc := WP.marked_generating_hasSum P g 0 (x : ℂ)
    (by rw [Complex.norm_of_nonneg hx.1]; exact hx.2)
  have hs := WP.TightConnected.connected_real_taylor_hasSum (WP.Phi P g) x
    (by simpa only [iteratedDeriv_zero] using hsc)
  have hle := hs.summable.le_tsum 0 (fun j _ => mul_nonneg (hc j) (pow_nonneg hx.1 j))
  rw [hs.tsum_eq] at hle
  simp only [pow_zero, mul_one] at hle
  have hp : 0 < WP.realCoeff (WP.Phi P g) 0 := by
    simpa only [WP.realCoeff, WP.coeff, WP.markedF, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_zero] using unmarked_origin_pos P g hg
  simpa only [WP.markedF, iteratedDeriv_zero, pow_zero, mul_one] using hp.trans_le hle

end WP.V5.Stage1.ShortTight
