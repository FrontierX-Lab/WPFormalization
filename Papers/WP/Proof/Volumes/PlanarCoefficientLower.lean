import Papers.WP.Proof.Volumes.PlanarRemainder
import Papers.WP.Proof.Analysis.InverseSquareRootCoefficients
import Papers.WP.Proof.Volumes.FixedGenusUpper

noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis

lemma planarRemainder_realCoeff (d : CriticalFoldData) (P : PsiTheory) (n : ℕ) :
    realCoeff (planarRemainder d P) n = realCoeff (universalV P) n -
      d.c⁻¹*realCoeff (fun z : ℂ => (Complex.sqrt (1-z/(xCritical:ℂ)))⁻¹) n := by
  have hz : ‖(0:ℂ)‖ < xCritical := by simpa using critical_x_pos
  have hU : AnalyticAt ℂ (universalV P) 0 := by
    change AnalyticAt ℂ (iteratedDeriv 3 (Phi P 0)) 0
    simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P 0 0 hz).iterated_deriv 3
  have hS : AnalyticAt ℂ (fun z => (criticalRootParameter z)⁻¹) 0 :=
    (criticalRootParameter_analytic 0 hz).inv (criticalRootParameter_ne_zero 0 hz)
  have he : planarRemainder d P =
      (fun z => universalV P z-(d.c:ℂ)⁻¹*(criticalRootParameter z)⁻¹) := by
    funext z
    simp only [planarRemainder,div_eq_mul_inv]
  rw [he]
  have hlead : AnalyticAt ℂ (fun z => (d.c:ℂ)⁻¹*(criticalRootParameter z)⁻¹) 0 :=
    analyticAt_const.mul hS
  have h := taylor_sub hU hlead
  rw [taylor_const_mul] at h
  have hc := congrArg (fun F : PowerSeries ℂ => (PowerSeries.coeff n F).re) h
  simpa only [taylor_coeff,map_sub,Complex.sub_re,PowerSeries.coeff_C_mul,Complex.mul_re,
    ←Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realCoeff,
    criticalRootParameter] using hc

lemma polynomial_error_below_square_root (a D : ℝ) (ha : 0 < a) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, D/((n:ℝ)+1) ≤ a/(4*Real.sqrt ((n:ℝ)+2)) := by
  let q : ℝ := 8*D/a
  have hq : 0 ≤ q := by dsimp [q];positivity
  let N : ℕ := Nat.ceil (q^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hq2 : q^2 ≤ (n:ℝ)+1 := by
    have hN : q^2 ≤ (N:ℝ) := Nat.le_ceil _
    have hnR : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hqroot : q ≤ Real.sqrt ((n:ℝ)+1) :=
    (Real.le_sqrt hq (by positivity)).mpr hq2
  have hqmul : 8*D ≤ a*Real.sqrt ((n:ℝ)+1) := by
    have hh := (div_le_iff₀ ha).mp hqroot
    simpa only [q,mul_comm] using hh
  have hs1 : (Real.sqrt ((n:ℝ)+1))^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hs2 : (Real.sqrt ((n:ℝ)+2))^2=(n:ℝ)+2 := Real.sq_sqrt (by positivity)
  have hsqrt : Real.sqrt ((n:ℝ)+2) ≤ 2*Real.sqrt ((n:ℝ)+1) := by
    nlinarith [Real.sqrt_nonneg ((n:ℝ)+1),Real.sqrt_nonneg ((n:ℝ)+2),Nat.cast_nonneg (α:=ℝ) n]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h₁ := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4*D by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hqmul (Real.sqrt_nonneg ((n:ℝ)+1))
  nlinarith

lemma planar_coefficients_lower_of_remainder (d : CriticalFoldData) (P : PsiTheory)
    (D : ℝ) (hD : 0 ≤ D)
    (hrem : ∀ n : ℕ, -D/((n:ℝ)+1) ≤ realCoeff (planarRemainder d P) (n+1)*xCritical^(n+1)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1) := by
  have ha : 0 < d.c⁻¹ := inv_pos.mpr d.c_pos
  refine ⟨d.c⁻¹/4,div_pos ha (by norm_num),?_⟩
  filter_upwards [polynomial_error_below_square_root d.c⁻¹ D ha hD] with n hn
  have hsr := inverseSquareRoot_scaled_coeff_lower xCritical critical_x_pos (n+1)
  have hpR : 0 < xCritical^(n+1) := pow_pos critical_x_pos _
  have hs : 1/(2*Real.sqrt ((n:ℝ)+2)) ≤
      realCoeff (fun z : ℂ => (Complex.sqrt (1-z/(xCritical:ℂ)))⁻¹) (n+1)*xCritical^(n+1) := by
    have hh := mul_le_mul_of_nonneg_right hsr hpR.le
    have he : xCritical⁻¹^(n+1)/(2*Real.sqrt (((n+1:ℕ):ℝ)+1))*xCritical^(n+1) =
        1/(2*Real.sqrt ((n:ℝ)+2)) := by
      push_cast
      rw [inv_pow]
      field_simp
      ring
    rwa [he] at hh
  have hscale := mul_le_mul_of_nonneg_left hs ha.le
  have hR := hrem n
  rw [planarRemainder_realCoeff,neg_div] at hR
  have hc : d.c⁻¹/(4*Real.sqrt ((n:ℝ)+2)) ≤
      realCoeff (universalV P) (n+1)*xCritical^(n+1) := by
    have he : d.c⁻¹*(1/(2*Real.sqrt ((n:ℝ)+2))) =
        2*(d.c⁻¹/(4*Real.sqrt ((n:ℝ)+2))) := by ring
    rw [he] at hscale
    nlinarith only [hn,hR,hscale]
  have hsq : Real.sqrt ((n:ℝ)+2) ≤ (n:ℝ)+2 := by
    have he := Real.sq_sqrt (show (0:ℝ)≤(n:ℝ)+2 by positivity)
    nlinarith [Real.sqrt_nonneg ((n:ℝ)+2),Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ = d.c⁻¹/(4*((n:ℝ)+2)) := by rw [div_div]
    _ ≤ d.c⁻¹/(4*Real.sqrt ((n:ℝ)+2)) :=
      div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    _ ≤ _ := hc

end WP.Analysis
