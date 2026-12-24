import Papers.WP.Proof.HigherOrder.V5ActualWeightedGaussianCoefficients
import Papers.WP.Proof.HigherOrder.V5MarkedEulerOriginBounds
import Papers.WP.Proof.Volumes.BoundaryTiltContinuity
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder Set Filter Asymptotics
open scoped Topology

lemma origin_small_positive_mean : ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),
    x∈Ioo (0:ℝ) xCritical ∧ 0 < Psi x ∧ Psi x < 1 := by
  have hlim : Tendsto Psi (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [WP.Analysis.Psi_zero_value] using
      (WP.Analysis.Psi_analyticAt_interior 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩).continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds WP.Analysis.xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds,
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))).filter_mono nhdsWithin_le_nhds]
    with x hxp hxc hψ
  exact ⟨⟨hxp,hxc⟩,WP.V5.Stage1.NormalizedRadius.actual_mean_pos x ⟨hxp,hxc⟩,hψ⟩

lemma gaussian_moment_origin_weight (p:ℕ) (hp:1  ≤  p) (N q:ℕ) :
    (fun x:ℝ=>shiftedGaussianR q (extractionExpPolynomial p x N))
      =O[𝓝[>] (0:ℝ)] (fun x=>(Real.sqrt (Psi x)^N)⁻¹) := by
  obtain ⟨D,-,hbound⟩ := actual_weighted_gaussian_moments p hp N q
  apply IsBigO.of_bound D
  filter_upwards [origin_small_positive_mean] with x hx
  have hs:0 < Real.sqrt (Psi x) := Real.sqrt_pos.mpr hx.2.1
  have hpw:0 < Real.sqrt (Psi x)^N := pow_pos hs _
  have hh := hbound x hx.1
  rw [min_eq_right hx.2.2.le,abs_mul,abs_of_pos hpw] at hh
  have hd : |shiftedGaussianR q (extractionExpPolynomial p x N)|  ≤  D/Real.sqrt (Psi x)^N := by
    apply (le_div_iff₀ hpw).mpr
    simpa only [mul_comm] using hh
  simpa only [Real.norm_eq_abs,abs_inv,abs_of_pos hpw,div_eq_mul_inv] using hd

lemma marked_taylor_origin_weight (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (s q:ℕ) :
    (fun x:ℝ=>((euler^[q]) (fun t=>markedCoefficient P p s (inverseY t))) x/
      (q.factorial*(Real.sqrt (euler Psi x))^q))
      =O[𝓝[>] (0:ℝ)] (fun x=>(Real.sqrt (Psi x)^q)⁻¹) := by
  obtain ⟨C,hC,hbound⟩ := (actual_marked_euler_origin_bounded P p hp s q).exists_pos
  apply IsBigO.of_bound C
  filter_upwards [origin_small_positive_mean,hbound.bound.filter_mono nhdsWithin_le_nhds] with x hx hE
  have hs:0 < Real.sqrt (Psi x) := Real.sqrt_pos.mpr hx.2.1
  have hv:0 < Real.sqrt (euler Psi x) := Real.sqrt_pos.mpr
    (mul_pos hx.1.1 (WP.Analysis.Psi_deriv_pos_interior x ⟨hx.1.1.le,hx.1.2⟩))
  have hsv:Real.sqrt (Psi x)  ≤  Real.sqrt (euler Psi x) :=
    Real.sqrt_le_sqrt (WP.BoundaryConvolution.boundary_variance_ge_mean x hx.1)
  have hden : Real.sqrt (Psi x)^q  ≤  (q.factorial:ℝ)*(Real.sqrt (euler Psi x))^q := by
    have hfac:(1:ℝ)  ≤  q.factorial := by
      have hf:1 ≤ q.factorial := Nat.factorial_pos q
      exact_mod_cast hf
    exact (pow_le_pow_left₀ hs.le hsv _).trans
      (le_mul_of_one_le_left (pow_nonneg hv.le _) hfac)
  have hpos:0 < (q.factorial:ℝ)*(Real.sqrt (euler Psi x))^q := by positivity
  have hE' : |((euler^[q]) (fun t=>markedCoefficient P p s (inverseY t))) x|  ≤  C := by
    simpa only [Real.norm_eq_abs,norm_one,mul_one] using hE
  have hh : |((euler^[q]) (fun t=>markedCoefficient P p s (inverseY t))) x/
      (q.factorial*(Real.sqrt (euler Psi x))^q)|  ≤  C/Real.sqrt (Psi x)^q := by
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right hE' hpos.le).trans
      (div_le_div_of_nonneg_left hC.le (pow_pos hs _) hden)
  simpa only [Real.norm_eq_abs,abs_inv,abs_of_pos (pow_pos hs q),div_eq_mul_inv] using hh
end WP.HigherOrder.V5
