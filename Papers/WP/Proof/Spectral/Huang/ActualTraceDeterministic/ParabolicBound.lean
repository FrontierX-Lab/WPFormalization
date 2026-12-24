import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelNorm
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialFourierDerivative
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-! The original finite harmonic factor in the deterministic parabolic trace bound. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory Filter DetectorProof CriticalCountProof
open scoped _root_.Topology

private theorem base_real_polynomial_norm : realPolynomialNorm (1 : Polynomial ℝ) = 1 := by
  unfold realPolynomialNorm
  simp only [Polynomial.eval_one,abs_one]
  rw [(Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)).image_const,csSup_singleton]

private def cuspHarmonicCount (z : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k:ℝ)⁻¹

private theorem cusp_harmonic_nonneg (z : ℝ) : 0 ≤ cuspHarmonicCount z := by
  unfold cuspHarmonicCount
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem cusp_harmonic_measurable : Measurable cuspHarmonicCount := by
  exact (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,(k:ℝ)⁻¹)).comp
    Nat.measurable_floor

private theorem cusp_harmonic_mono : Monotone cuspHarmonicCount := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) (fun _ _ _ => by positivity)

private theorem cusp_harmonic_log_bound (z : ℝ) :
    cuspHarmonicCount z ≤ 1 + Real.log (max 1 z) := by
  by_cases hz : 1 ≤ z
  · simpa only [cuspHarmonicCount, max_eq_right hz, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_floor_le_one_add_log z hz
  · have hN : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hz)
    simp [cuspHarmonicCount,hN,max_eq_left (le_of_not_ge hz)]

private theorem derivative_zero_above_support {f : ℝ → ℝ} {T B : ℝ}
    (hf : HuangTest f T B) {u : ℝ} (hu : T < u) : deriv f u = 0 := by
  have hE : f =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact hf.2.2.2.2.2 v (hv.trans_le (le_abs_self v))
  rw [hE.deriv_eq, deriv_const]

private theorem radial_zero_above_support {f : ℝ → ℝ} {T B : ℝ}
    (hf : HuangTest f T B) {r : ℝ} (hr : T ≤ r) : radialKernel f r = 0 := by
  unfold radialKernel
  have hZ : (∫ u in Ioi r, deriv f u / √(Real.cosh u-Real.cosh r)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [derivative_zero_above_support hf (hr.trans_lt hu),zero_div]
  rw [hZ,mul_zero]

set_option maxHeartbeats 3000000 in
-- The logarithmic tail estimate exchanges the radial and cusp integrals.
/-- The actual cusp term is bounded by the original derivative L¹ mass
times the logarithmic harmonic cutoff. The upper integration radius can
be any R at least the actual support T. -/
private theorem parabolic_from_derivative_abs
    {f : ℝ → ℝ} {T B : ℝ} (hf : HuangTest f T B)
    (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (Y R : ℝ) (hY : 0 ≤ Y) (hTR : T ≤ R) :
    |2*∫ r in Icc 0 R, radialKernel f r * Real.cosh (r/2) *
      cuspHarmonicCount (2*Y*Real.sinh (r/2))| ≤
      (∫ u in Ioi 0, |deriv f u|) * (1 + Real.log (max 1 (2*Y*Real.sinh (T/2)))) := by
  let K (r : ℝ) := radialKernel f r * Real.cosh (r/2)
  let N (r : ℝ) := cuspHarmonicCount (2*Y*Real.sinh (r/2))
  let c := 1 + Real.log (max 1 (2*Y*Real.sinh (T/2)))
  have hc : 0 ≤ c := by
    unfold c
    exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  have hiD : Integrable (deriv f) := (hs.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (huang_test_hasCompactSupport hf).deriv
  obtain ⟨hiK,hK⟩ := abel_weighted_absolute_integral (deriv f)
    (hs.continuous_deriv (by simp)).measurable hiD.integrableOn
  change IntegrableOn K (Ioi 0) volume at hiK
  change 2*(∫ r in Ioi 0, |K r|) ≤ ∫ u in Ioi 0, |deriv f u| at hK
  have hMN : Measurable N := cusp_harmonic_measurable.comp (by fun_prop)
  have hBound (r : ℝ) (hr : r ∈ Ioc (0:ℝ) T) : ‖N r‖ ≤ c := by
    rw [Real.norm_eq_abs,abs_of_nonneg (cusp_harmonic_nonneg _)]
    apply (cusp_harmonic_mono ?_).trans (cusp_harmonic_log_bound _)
    exact mul_le_mul_of_nonneg_left
      (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hr.2 (by norm_num)))
      (mul_nonneg (by norm_num) hY)
  have hiKT : IntegrableOn K (Ioc 0 T) volume :=
    hiK.mono_set Ioc_subset_Ioi_self
  have hiKN : IntegrableOn (fun r => K r * N r) (Ioc 0 T) volume := by
    refine hiKT.mul_bdd (c := c) hMN.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact hBound r hr
  have hSet : (∫ r in Icc 0 R, K r * N r) = ∫ r in Ioc 0 T, K r * N r := by
    rw [integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hTR)
    intro r hr
    have hrt : T < r := lt_of_not_ge (fun h => hr.2 ⟨hr.1.1,h⟩)
    unfold K
    rw [radial_zero_above_support hf hrt.le,zero_mul,zero_mul]
  have hMono : (∫ r in Ioc 0 T, |K r|) ≤ ∫ r in Ioi 0, |K r| :=
    setIntegral_mono_set hiK.abs (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  change |2*(∫ r in Icc 0 R, K r * N r)| ≤ _
  rw [hSet,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(∫ r in Ioc 0 T, |K r * N r|) := mul_le_mul_of_nonneg_left
      (abs_integral_le_integral_abs) (by norm_num)
    _ ≤ 2*(∫ r in Ioc 0 T, c*|K r|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on hiKN.abs (hiKT.abs.const_mul c) measurableSet_Ioc
      intro r hr
      rw [abs_mul,mul_comm c]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hBound r hr) (abs_nonneg _)
    _ = (2*(∫ r in Ioc 0 T, |K r|))*c := by rw [integral_const_mul]; ring
    _ ≤ (2*(∫ r in Ioi 0, |K r|))*c := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hc

set_option maxHeartbeats 3000000 in
-- The derivative comparison changes the interval and norm integral representations.
private theorem derivative_abs_integral_bound {f : ℝ → ℝ} {T B D : ℝ}
    (hf : HuangTest f T B) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hD : ∀ u, |deriv f u| ≤ D) :
    (∫ u in Ioi 0, |deriv f u|) ≤ T*D := by
  have hi : Integrable (deriv f) := (hs.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (huang_test_hasCompactSupport hf).deriv
  have hSet : (∫ u in Ioi 0, |deriv f u|) = ∫ u in Ioc 0 T, |deriv f u| := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro u hu
    rw [derivative_zero_above_support hf (lt_of_not_ge (fun h => hu.2 ⟨hu.1,h⟩)), abs_zero]
  rw [hSet]
  have hFin : (volume : Measure ℝ) (Ioc 0 T) ≠ ⊤ := by simp [Real.volume_Ioc]
  calc
    _ ≤ ∫ u in Ioc 0 T, D :=
      setIntegral_mono_on hi.abs.integrableOn (integrableOn_const hFin) measurableSet_Ioc
        (fun u _ => hD u)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal hf.1]

set_option maxHeartbeats 3000000 in
-- The trace bound assembles the cutoff, harmonic and Fourier derivative estimates.
/-- The original parabolic term with Y=3e^{LQ} is controlled by the actual
Fourier derivative first moment, retaining an arbitrary valid support L.
The literal linear test uses the fixed support L even when Q grows. -/
theorem original_parabolic_trace_bounds
    (b : HuangBump) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) :
    ∃ J C : ℝ, 0 ≤ J ∧ 0 ≤ C ∧
      (∀ (Q : ℕ) (q : Polynomial ℝ), 1 ≤ Q → (Polynomial.X*q).natDegree ≤ Q →
        |parabolicTerm b q L Q| ≤ J*(Q:ℝ)^2*realPolynomialNorm q) ∧
      ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ C*(Q:ℝ) := by
  let F := (1/(2*Real.pi)) * ∫ r : ℝ, |r| *(LeadingMeasure.leadingRealMultiplier b r : ℝ)
  let J := L*F*(1+Real.log 3+3*L/2)
  let C := L*F*(1+L+Real.log (max 1 (6*Real.sinh (L/2))))
  have hF : 0 ≤ F := mul_nonneg (by positivity) (integral_nonneg fun r =>
    mul_nonneg (abs_nonneg _) (LeadingMeasure.leadingRealMultiplier b r).property.1)
  have hN (q : Polynomial ℝ) : 0 ≤ realPolynomialNorm q := by
    unfold realPolynomialNorm
    have hC : Continuous fun x : ℝ => q.eval x := q.continuous
    exact (abs_nonneg (q.eval 0)).trans
      (le_csSup (isCompact_Icc.bddAbove_image hC.abs.continuousOn) ⟨0,by simp,rfl⟩)
  have hLog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hCJ : 0 ≤ J := by unfold J; positivity
  have hCC : 0 ≤ C := by
    have hLog : 0 ≤ Real.log (max 1 (6*Real.sinh (L/2))) :=
      Real.log_nonneg (le_max_left _ _)
    unfold C
    positivity
  refine ⟨J,C,hCJ,hCC,?_,?_⟩
  · intro Q q hQ hdeg
    let T := (Q:ℝ)*L
    let Y := truncationHeight L Q
    let H := huangPolynomialTest b (Polynomial.X*q)
    let N := realPolynomialNorm q
    have hY : 0 ≤ Y := by unfold Y truncationHeight; positivity
    have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have hT : 0 ≤ T := by unfold T; positivity
    have hTest : HuangTest H T ((∑ j ∈ (Polynomial.X*q).support, |(Polynomial.X*q).coeff j|)*B) :=
      polynomial_test_admissible b L B hL0 hB hTests (Polynomial.X*q) Q hdeg
    have hS : ContDiff ℝ (⊤ : ℕ∞) H := original_polynomial_test_smooth b (Polynomial.X*q)
    have hDer : (∫ u in Ioi 0, |deriv H u|) ≤ T*(F*N) :=
      derivative_abs_integral_bound hTest hS (original_polynomial_deriv_uniform_bound b q)
    have hMax : max 1 (2*Y*Real.sinh (T/2)) ≤ 3*Real.exp (3*T/2) := by
      have hE : 1 ≤ Real.exp (3*T/2) := Real.one_le_exp (by positivity)
      apply max_le
      · linarith
      · have hS0 : 2*Real.sinh (T/2) ≤ Real.exp (T/2) := by
          rw [Real.sinh_eq]
          linarith [Real.exp_pos (-(T/2))]
        have h := mul_le_mul_of_nonneg_left hS0 hY
        calc
          _ = Y*(2*Real.sinh (T/2)) := by ring
          _ ≤ Y*Real.exp (T/2) := h
          _ = _ := by
            unfold Y truncationHeight
            rw [mul_assoc,← Real.exp_add]
            congr 2
            unfold T
            ring
    have hLog : Real.log (max 1 (2*Y*Real.sinh (T/2))) ≤ Real.log 3 + 3*T/2 := by
      have hm := Real.strictMonoOn_log.monotoneOn
        (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left 1 (2*Y*Real.sinh (T/2)))))
        (mem_Ioi.mpr (by positivity : 0 < 3*Real.exp (3*T/2))) hMax
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hm
    have hPref : 1 + Real.log (max 1 (2*Y*Real.sinh (T/2))) ≤
        (Q:ℝ)*(1+Real.log 3+3*L/2) := by
      have he : 1 + Real.log 3 ≤ (Q:ℝ)*(1+Real.log 3) :=
        le_mul_of_one_le_left (by linarith) hQ'
      unfold T at hLog
      nlinarith only [hLog,he]
    have hPar := parabolic_from_derivative_abs hTest hS Y T hY le_rfl
    change |parabolicTerm b q L Q| ≤ _ at hPar
    refine hPar.trans ?_
    calc
      _ ≤ (T*(F*N))*((Q:ℝ)*(1+Real.log 3+3*L/2)) := by
        exact mul_le_mul hDer hPref
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _)))
          (mul_nonneg hT (mul_nonneg hF (hN q)))
      _ = _ := by unfold J T N; ring
  · intro Q hQ
    let Y := truncationHeight L Q
    let R := (Q:ℝ)*L
    let H := huangPolynomialTest b (Polynomial.X*(1:Polynomial ℝ))
    have hY : 0 ≤ Y := by unfold Y truncationHeight; positivity
    have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    have hR : L ≤ R := le_mul_of_one_le_left hL0 hQ'
    have hX : huangPolynomialTest b (Polynomial.X : Polynomial ℝ) = huangConvolutionTest b 1 := by
      simpa only [pow_one] using polynomialTest_X_pow b 1
    have hTest : HuangTest H L B := by
      simpa only [H,mul_one,hX,Nat.cast_one,one_mul] using hTests 1 le_rfl
    have hS : ContDiff ℝ (⊤ : ℕ∞) H := original_polynomial_test_smooth b _
    have hDer : (∫ u in Ioi 0, |deriv H u|) ≤ L*F := by
      apply derivative_abs_integral_bound hTest hS
      intro u
      simpa only [H,F,base_real_polynomial_norm,mul_one] using
        original_polynomial_deriv_uniform_bound b 1 u
    let k := max 1 (6*Real.sinh (L/2))
    have hE : 1 ≤ Real.exp (L*(Q:ℝ)) := Real.one_le_exp (by positivity)
    have hMax : max 1 (2*Y*Real.sinh (L/2)) ≤ Real.exp (L*(Q:ℝ))*k := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le hE (le_max_left _ _)
      · calc
          _ = Real.exp (L*(Q:ℝ))*(6*Real.sinh (L/2)) := by unfold Y truncationHeight; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
    have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
    have hLog : Real.log (max 1 (2*Y*Real.sinh (L/2))) ≤ L*(Q:ℝ)+Real.log k := by
      have hm := Real.strictMonoOn_log.monotoneOn
        (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left 1 (2*Y*Real.sinh (L/2)))))
        (mem_Ioi.mpr (mul_pos (Real.exp_pos (L*(Q:ℝ))) hk)) hMax
      rwa [Real.log_mul (Real.exp_pos _).ne' hk.ne',Real.log_exp] at hm
    have hK : 0 ≤ Real.log k := Real.log_nonneg (le_max_left _ _)
    have hPref : 1 + Real.log (max 1 (2*Y*Real.sinh (L/2))) ≤
        (Q:ℝ)*(1+L+Real.log k) := by
      have he : 1 + Real.log k ≤ (Q:ℝ)*(1+Real.log k) :=
        le_mul_of_one_le_left (by linarith) hQ'
      nlinarith only [hLog,he]
    have hPar := parabolic_from_derivative_abs hTest hS Y R hY hR
    change |parabolicTerm b 1 L Q| ≤ _ at hPar
    refine hPar.trans ?_
    calc
      _ ≤ L*F*((Q:ℝ)*(1+L+Real.log k)) :=
        mul_le_mul hDer hPref (add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _)))
          (mul_nonneg hL0 hF)
      _ = _ := by unfold C k; ring

end WP.V5.Spectral.ActualTraceDeterministic
