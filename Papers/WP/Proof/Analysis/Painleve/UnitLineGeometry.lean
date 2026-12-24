import Papers.WP.Proof.Analysis.Painleve.ThresholdCenters

noncomputable section
namespace WP.Analysis.PainleveLineContinuation

theorem unit_line_dist (z₀ : ℂ) {d : ℂ} (hd : ‖d‖=1) (a b : ℝ) :
    dist (z₀+(a : ℂ)*d) (z₀+(b : ℂ)*d)=|a-b| := by
  rw [dist_eq_norm]
  have he : z₀+(a : ℂ)*d-(z₀+(b : ℂ)*d)=((a-b : ℝ) : ℂ)*d := by
    rw [Complex.ofReal_sub]
    ring
  rw [he,norm_mul,hd,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem unit_line_norm_le (z₀ : ℂ) {d : ℂ} (hd : ‖d‖=1) {t L : ℝ} (ht : 0≤t) (htL : t≤L) :
    ‖z₀+(t : ℂ)*d‖≤‖z₀‖+L := by
  have h := norm_add_le z₀ ((t : ℂ)*d)
  rw [norm_mul,hd,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at h
  linarith

/-- The regular segment from the old endpoint to the new threshold preserves
the fixed detour energy budget, because π dominates the straight-line cost. -/
theorem threshold_energy_budget {A K q t L H₀ H : ℝ}
    (hA : 0≤A) (ht : 0≤t) (hqt : q+t≤L)
    (h₀ : H₀≤K+12*A*Real.pi*q) (h : H≤H₀+12*A*t) :
    H≤K+12*(Real.pi*L)*A := by
  have hpi : (1 : ℝ)≤Real.pi := le_trans (by norm_num) Real.two_le_pi
  have hlen : Real.pi*q+t≤Real.pi*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hpi) ht]
  nlinarith [mul_nonneg (by positivity : 0≤12*A) (sub_nonneg.mpr hlen)]

end WP.Analysis.PainleveLineContinuation
