import Papers.WP.Proof.Volumes.FixedGenusPuiseux
import Papers.WP.Proof.Volumes.FixedGenusNormalization
noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

lemma third_coefficients_nonnegative (P : PsiTheory) (g n : ℕ) :
    0 ≤ realCoeff (iteratedDeriv 3 (Phi P g)) n ∧
      (WP.coeff (iteratedDeriv 3 (Phi P g)) n).im=0 := by
  have hcoeff : WP.coeff (iteratedDeriv 3 (Phi P g)) n =
      ((shifted P g (List.replicate (n+3) 0) 0/(n.factorial:ℝ):ℝ):ℂ) := by
    rw [WP.coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
      PositiveConvolution.Phi_iteratedDeriv_zero]
    push_cast
    rfl
  change 0 ≤ (WP.coeff _ n).re ∧ _
  rw [hcoeff,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_nonneg (shifted_zero_nonneg_nonempty P g (n+3) (by omega)
    0 ⟨le_rfl,y₀_pos⟩) (by positivity),rfl⟩

lemma third_coefficient_radial_bound (P : PsiTheory) (g n : ℕ)
    (r : ℝ) (hr : r ∈ Ico 0 xCritical) :
    realCoeff (iteratedDeriv 3 (Phi P g)) n*r^n ≤
      ‖iteratedDeriv 3 (Phi P g) (r:ℂ)‖ := by
  have hs := PositiveConvolution.analytic_ball_hasSum (iteratedDeriv 3 (Phi P g))
    xCritical critical_x_pos
    (fun z hz => by simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P g z hz).iterated_deriv 3)
    (r:ℂ) (by simpa [abs_of_nonneg hr.1] using hr.2)
  have hc (j : ℕ) : WP.coeff (iteratedDeriv 3 (Phi P g)) j =
      (realCoeff (iteratedDeriv 3 (Phi P g)) j:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (third_coefficients_nonnegative P g j).2
  have hsR := Complex.reCLM.hasSum hs
  change HasSum (fun j => (WP.coeff (iteratedDeriv 3 (Phi P g)) j*(r:ℂ)^j).re) _ at hsR
  simp only [hc,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re] at hsR
  have hle := hsR.summable.le_tsum n (fun j _ =>
    mul_nonneg (third_coefficients_nonnegative P g j).1 (pow_nonneg hr.1 _))
  rw [hsR.tsum_eq] at hle
  exact hle.trans (Complex.re_le_norm _)

lemma radial_inverse_power_bound (n : ℕ) :
    (1-1/((n:ℝ)+2))⁻¹^n ≤ Real.exp 1 := by
  have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
  have he : (1-1/((n:ℝ)+2))⁻¹ = 1+1/((n:ℝ)+1) := by
    have hgap : 1-1/((n:ℝ)+2) = ((n:ℝ)+1)/((n:ℝ)+2) := by field_simp;ring
    rw [hgap,inv_div]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ (Real.exp (1/((n:ℝ)+1)))^n := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (1/((n:ℝ)+1))
    _ = Real.exp ((n:ℝ)*(1/((n:ℝ)+1))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [mul_one_div]
      exact (div_le_one hn).mpr (by linarith)

lemma third_radial_polynomial_bound (P : PsiTheory) (g : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      (1/((n:ℝ)+2))^(5*g+1) *
        ‖iteratedDeriv 3 (Phi P g) ((xCritical*(1-1/((n:ℝ)+2)):ℝ):ℂ)‖ ≤ M := by
  obtain ⟨d⟩ := exists_criticalFoldData
  have hs : Stable g 3 := by unfold Stable;omega
  have h := marked_scaled_critical_tendsto d P g 3 hs
  rw [third_pole_order] at h
  let K : ℝ := criticalCoefficient P g 3/d.c^(5*g+1)
  let M : ℝ := ‖(K:ℂ)‖+1
  have hM : 0 < M := by dsimp [M];positivity
  have heps : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
        tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R:=ℝ))
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    · exact Eventually.of_forall (fun n => by change (0:ℝ)<1/((n:ℝ)+2);positivity)
  have hb : ∀ᶠ n : ℕ in atTop,
      ‖((Real.sqrt (1/((n:ℝ)+2)):ℝ):ℂ)^(5*g+1) *
        iteratedDeriv 3 (Phi P g) ((xCritical*(1-1/((n:ℝ)+2)):ℝ):ℂ)‖ < M :=
    (h.comp heps).norm.eventually (eventually_lt_nhds (by dsimp [M,K];linarith))
  refine ⟨M,hM,?_⟩
  filter_upwards [hb] with n hn
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hnon : (0:ℝ) ≤ 1/((n:ℝ)+2) := by positivity
  have hsmall : 1/((n:ℝ)+2) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hsq : 1/((n:ℝ)+2) ≤ Real.sqrt (1/((n:ℝ)+2)) :=
    (Real.le_sqrt hnon hnon).mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon hsq _) (norm_nonneg _)).trans hn.le

/-- Genuine individual-coefficient polynomial upper bound, all fixed genera. -/
theorem third_coefficient_polynomial_upper (P : PsiTheory) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      realCoeff (iteratedDeriv 3 (Phi P g)) n*xCritical^n ≤ C*((n:ℝ)+2)^(5*g+1) := by
  obtain ⟨M,hM,hbound⟩ := third_radial_polynomial_bound P g
  refine ⟨Real.exp 1*M,mul_pos (Real.exp_pos _) hM,?_⟩
  filter_upwards [hbound] with n hn
  let b : ℝ := 1-1/((n:ℝ)+2)
  have hb : 0 < b := by
    dsimp [b]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hb1 : b < 1 := by
    dsimp [b]
    have : (0:ℝ)<1/((n:ℝ)+2) := by positivity
    linarith
  have hr : xCritical*b ∈ Ico 0 xCritical :=
    ⟨(mul_pos critical_x_pos hb).le,by simpa only [mul_one] using mul_lt_mul_of_pos_left hb1 critical_x_pos⟩
  have hc := third_coefficient_radial_bound P g n (xCritical*b) hr
  have hn' : ‖iteratedDeriv 3 (Phi P g) ((xCritical*b:ℝ):ℂ)‖ ≤ M*((n:ℝ)+2)^(5*g+1) := by
    dsimp [b]
    have hp : (0:ℝ)<((n:ℝ)+2)^(5*g+1) := by positivity
    rw [div_pow,one_pow,one_div] at hn
    simpa only [mul_comm] using (inv_mul_le_iff₀ hp).mp hn
  have he : realCoeff (iteratedDeriv 3 (Phi P g)) n*xCritical^n =
      (realCoeff (iteratedDeriv 3 (Phi P g)) n*(xCritical*b)^n)*b⁻¹^n := by
    rw [mul_pow,inv_pow]
    field_simp
  rw [he]
  calc
    _ ≤ ‖iteratedDeriv 3 (Phi P g) ((xCritical*b:ℝ):ℂ)‖ * b⁻¹^n :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (M*((n:ℝ)+2)^(5*g+1))*Real.exp 1 :=
      mul_le_mul hn' (radial_inverse_power_bound n) (by positivity) (by positivity)
    _ = _ := by ring

lemma shifted_zero_pos_from_lower (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    0 < shifted P g (List.replicate p 0) Y := by
  have hcritical : 0 < normalized P g (List.replicate p 0) y₀ := by
    have he : normalized P g (List.replicate p 0) y₀ =
        (3:ℝ)^(dimension g p) *
          P.psi g (List.replicate p 0 ++ List.replicate (dimension g p) 2) /
          (dimension g p).factorial := by simp [normalized,hs,deficit,pure,oddFactorial]
    rw [he]
    exact div_pos (mul_pos (by positivity) (critical_psi_pos P g p hs)) (by positivity)
  have hnorm := hcritical.trans_le
    (normalized_pi_le P g (List.replicate p 0) (by simpa using hp) Y ⟨hY.1,hY.2.le⟩)
  rw [normalized,ite_eq_right (ne_of_lt hY.2)] at hnorm
  exact pos_of_mul_pos_right hnorm
    (mul_nonneg (pow_nonneg (a_pos Y hY).le _) (pow_nonneg (r_pos Y hY).le _))

lemma third_coefficients_pos (P : PsiTheory) (g n : ℕ) :
    0 < realCoeff (iteratedDeriv 3 (Phi P g)) n := by
  rw [realCoeff,WP.coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,
    PositiveConvolution.Phi_iteratedDeriv_zero]
  have he : ((shifted P g (List.replicate (n+3) 0) 0:ℂ)/(n.factorial:ℂ)).re =
      shifted P g (List.replicate (n+3) 0) 0/(n.factorial:ℝ) := by norm_cast
  rw [he]
  exact div_pos (shifted_zero_pos_from_lower P g (n+3) (by omega)
    (by unfold Stable;omega) 0 ⟨le_rfl,y₀_pos⟩) (by positivity)

lemma normalizedVolume_shifted_pos (P : PsiTheory) (g n : ℕ) :
    0 < normalizedVolume P g (n+3) := by
  rw [normalizedVolume_third_coefficient]
  exact div_pos (mul_pos (mul_pos (by positivity) (third_coefficients_pos P g n))
    (by positivity)) (by positivity)

theorem normalizedVolume_exponential_polynomial_upper (P : PsiTheory) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      normalizedVolume P g (n+3)*(2*xCritical)^(n+3) ≤ C*((n:ℝ)+2)^(5*g+1) := by
  obtain ⟨M,hM,hbound⟩ := third_coefficient_polynomial_upper P g
  let A : ℝ := 8*xCritical^3*(Real.pi^2/2)^g
  have hA : 0 < A := by
    have hx := critical_x_pos
    dsimp [A]
    positivity
  refine ⟨A*M,mul_pos hA hM,?_⟩
  filter_upwards [hbound] with n hn
  rw [normalizedVolume_exponential_identity]
  have hr0 : 0 ≤ (n.factorial:ℝ)/(n+2*g).factorial := by positivity
  have hr1 : (n.factorial:ℝ)/(n+2*g).factorial ≤ 1 := by
    have h := (factorial_ratio_polynomial_bounds n (2*g)).2
    apply h.trans
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  calc
    _ ≤ (A*(M*((n:ℝ)+2)^(5*g+1)))*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn hA.le) hr1 hr0 (by positivity)
    _ = _ := by ring

/-- The upper half of the original logarithmic estimate, with the actual volume. -/
theorem normalizedVolume_logarithm_upper (P : PsiTheory) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (normalizedVolume P g (n+3)) + ((n+3:ℕ):ℝ)*Real.log (2*xCritical) ≤
        C*Real.log ((n:ℝ)+4) := by
  obtain ⟨M,hM,hbound⟩ := normalizedVolume_exponential_polynomial_upper P g
  let C : ℝ := |Real.log M|/Real.log 4+(5*g+1:ℕ)+1
  have hlog4 : 0 < Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with n hn
  have hv := normalizedVolume_shifted_pos P g n
  have hx : 0 < 2*xCritical := mul_pos (by norm_num) critical_x_pos
  have hh := Real.log_le_log (mul_pos hv (pow_pos hx _)) hn
  rw [Real.log_mul hv.ne' (pow_ne_zero _ hx.ne'),Real.log_pow,
    Real.log_mul hM.ne' (pow_ne_zero _ (by positivity)),Real.log_pow] at hh
  have hln : Real.log 4 ≤ Real.log ((n:ℝ)+4) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hlog : Real.log ((n:ℝ)+2) ≤ Real.log ((n:ℝ)+4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hc : Real.log M ≤ |Real.log M|/Real.log 4*Real.log ((n:ℝ)+4) := by
    calc
      _ ≤ |Real.log M| := le_abs_self _
      _ = |Real.log M|/Real.log 4*Real.log 4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hln (div_nonneg (abs_nonneg _) hlog4.le)
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (5*g+1))
  have hp : 0 ≤ Real.log ((n:ℝ)+4) := (hlog4.trans_le hln).le
  dsimp [C]
  nlinarith

/-- Exact upper half of the original external target, retaining its quantifiers. -/
theorem fixed_genus_normalized_volume_logarithm_upper (P : PsiTheory) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Stable g n →
      Real.log (normalizedVolume P g n)+(n:ℝ)*Real.log (2*xCritical) ≤
        C*Real.log ((n:ℝ)+1) := by
  obtain ⟨C,hC,hbound⟩ := normalizedVolume_logarithm_upper P g
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  refine ⟨C,hC,N+3,?_⟩
  intro n hn _
  have h := hN (n-3) (by omega)
  have he : n-3+3 = n := by omega
  have heR : ((n-3:ℕ):ℝ)+4 = (n:ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    ring
  simpa only [he,heR] using h

end WP.FixedGenus
