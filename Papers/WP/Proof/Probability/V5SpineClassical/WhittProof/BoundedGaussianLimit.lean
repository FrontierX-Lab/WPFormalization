import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.StoppedCharacteristicProduct

/-! A terminal Gaussian characteristic function from the observed bracket. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

/-- For bounded jumps tending to zero, the observed square sum determines
the limiting expectation of `exp(i M)` at the terminal index. -/
theorem bounded_martingale_terminal_characteristic_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n, Martingale (M n) (F n) (μ n))
    (N : ℕ → ℕ) (h₀ : ∀ n ω, M n 0 ω = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hD : ∀ n i, i < N n → ∀ ω, |rowIncrement (M n) i ω| ≤ r n)
    (v : ℝ) (hv : 0 ≤ v)
    (hV : ∀ δ > 0, Tendsto (fun n => (μ n).real
      {ω | δ < |rowOptionalBracket (M n) (N n) ω-v|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I*(M n (N n) ω:ℂ)) ∂μ n)
      atTop (𝓝 ((Real.exp (-v/2):ℝ):ℂ)) := by
  classical
  let b := v+1
  have hb : 0 < b := by dsimp [b]; linarith
  let c := Real.exp (-v/2)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  let K := 1+c*Real.exp ((b+1)/2)
  let φ (n : ℕ) (ω : Ω n) := Complex.exp (Complex.I*(M n (N n) ω:ℂ))
  let d (n : ℕ) := squareCappedIncrement (M n) b
  let P (n : ℕ) (ω : Ω n) := ∏ i ∈ range (N n),(1+Complex.I*(d n i ω:ℂ))
  have hPhiNorm (n : ℕ) (ω : Ω n) : ‖φ n ω‖ = 1 := by
    simp [φ,Complex.norm_exp,Complex.mul_re]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (1/4:ℝ) (ε/8)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδsmall : δ ≤ 1/4 := min_le_left _ _
  have hδε : δ ≤ ε/8 := min_le_right _ _
  let B (n : ℕ) : Set (Ω n) := {ω | δ < |rowOptionalBracket (M n) (N n) ω-v|}
  have hScaledR : Tendsto (fun n => r n*b) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using hr₀.mul_const b
  have hSmallR : ∀ᶠ n in atTop, r n < 1/2 ∧ r n*b < δ :=
    (hr₀.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).and
      (hScaledR.eventually (eventually_lt_nhds hδ))
  have hMass : ∀ᶠ n in atTop, K*(μ n).real (B n) < ε/2 := by
    have h := (hV δ hδ).const_mul K
    rw [mul_zero] at h
    exact h.eventually (eventually_lt_nhds (by linarith))
  apply eventually_atTop.mp
  filter_upwards [hSmallR,hMass] with n hRn hMassn
  have hVmeas : Measurable (rowOptionalBracket (M n) (N n)) :=
    (rowOptionalBracket_measurable (hM n) _ _ le_rfl).mono ((F n).le _) le_rfl
  have hB : MeasurableSet (B n) := measurableSet_lt measurable_const (hVmeas.sub_const v).abs
  have hPI : (∫ ω,P n ω ∂μ n) = 1 :=
    integral_square_capped_characteristic_product (hM n) (N n) b (r n) (hr n) (hD n)
  have hDP (i : ℕ) (hi : i < N n) (ω : Ω n) : |d n i ω| ≤ r n := by
    by_cases h : ω ∈ {ω | rowOptionalBracket (M n) i ω ≤ b}
    · simpa only [d,squareCappedIncrement,indicator_of_mem h] using hD n i hi ω
    · simp only [d,squareCappedIncrement,indicator_of_notMem h,abs_zero]
      exact hr n
  have hPM (i : ℕ) : Measurable (d n i) := by
    have he := (rowOptionalBracket_measurable (hM n) i i le_rfl).mono ((F n).le i) le_rfl
    have hd := (((hM n).stronglyMeasurable (i+1)).mono ((F n).le _)).measurable.sub
      (((hM n).stronglyMeasurable i).mono ((F n).le _)).measurable
    exact hd.indicator (measurableSet_le he measurable_const)
  have hPNorm (ω : Ω n) : ‖P n ω‖ ≤ Real.exp ((b+1)/2) := by
    have hSum := squareCappedIncrement_optional_bracket_le (M n) (N n) b (r n)
      hb.le (hr n) ω (fun i hi => hD n i hi ω)
    have hR : (r n)^2 ≤ 1 := by nlinarith only [hr n,hRn.1,sq_nonneg (r n-1/2)]
    exact (norm_characteristic_product_le (N n) (fun i => d n i ω)).trans
      (Real.exp_le_exp.mpr (by dsimp only [d]; linarith only [hSum,hR]))
  have hIntP : Integrable (P n) (μ n) := by
    apply Integrable.of_bound _ _ (Eventually.of_forall hPNorm)
    apply Measurable.aestronglyMeasurable
    unfold P
    apply Finset.measurable_prod
    intro i _
    exact measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hPM i)))
  have hIntΦ : Integrable (φ n) (μ n) := by
    apply Integrable.of_bound _ 1 (Eventually.of_forall fun ω => (hPhiNorm n ω).le)
    exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (((hM n).stronglyMeasurable (N n)).mono ((F n).le _)).measurable))).aestronglyMeasurable
  have hClose (ω : Ω n) : ‖φ n ω-(c:ℂ)*P n ω‖ ≤ ε/2+(B n).indicator (fun _ => K) ω := by
    by_cases hBad : ω ∈ B n
    · rw [indicator_of_mem hBad]
      apply (norm_sub_le _ _).trans
      rw [hPhiNorm,norm_mul,Complex.norm_of_nonneg hc]
      have hh := mul_le_mul_of_nonneg_left (hPNorm ω) hc
      dsimp only [K]
      linarith only [hh,hε]
    · rw [indicator_of_notMem hBad,add_zero]
      have hVar : |rowOptionalBracket (M n) (N n) ω-v| ≤ δ := le_of_not_gt hBad
      have hVb : rowOptionalBracket (M n) (N n) ω ≤ b := by
        dsimp only [b]
        linarith only [(abs_le.mp hVar).2,hδsmall]
      have hEq (i : ℕ) (hi : i ∈ range (N n)) : d n i ω = rowIncrement (M n) i ω :=
        squareCappedIncrement_eq_of_terminal_le (M n) (N n) b ω hVb i (mem_range.mp hi).le
      have hQ : (∑ i ∈ range (N n),(d n i ω)^2) = rowOptionalBracket (M n) (N n) ω :=
        sum_congr rfl (fun i hi => by rw [hEq i hi])
      have hPos : (∑ i ∈ range (N n),(d n i ω:ℂ)) = (M n (N n) ω:ℂ) := by
        rw [← Complex.ofReal_sum]
        congr 1
        have hh := sum_range_sub (fun i => M n i ω) (N n)
        rw [h₀,sub_zero] at hh
        exact (sum_congr rfl fun i hi => hEq i hi).trans hh
      obtain ⟨R,hR,hForm⟩ := characteristic_product_optional_bracket_expansion (N n)
        (fun i => d n i ω) (r n) hRn.1.le (fun i hi => hDP i hi ω)
      change ‖R‖ ≤ r n*(∑ i ∈ range (N n),(d n i ω)^2) at hR
      rw [hQ] at hR
      have hSmall : ‖R‖ ≤ δ := hR.trans ((mul_le_mul_of_nonneg_left hVb (hr n)).trans hRn.2.le)
      let z : ℂ := ((rowOptionalBracket (M n) (N n) ω:ℝ):ℂ)/2-(v:ℂ)/2+R
      have hz : ‖z‖ ≤ δ/2+δ := by
        apply (norm_add_le _ _).trans
        have h : (((rowOptionalBracket (M n) (N n) ω:ℝ):ℂ)/2-(v:ℂ)/2) =
            (((rowOptionalBracket (M n) (N n) ω-v)/2:ℝ):ℂ) := by push_cast; ring
        rw [h,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact add_le_add (div_le_div_of_nonneg_right hVar (by norm_num)) hSmall
      have hFac : (c:ℂ)*P n ω = φ n ω*Complex.exp z := by
        dsimp only [P,c,φ,z]
        rw [hForm,hQ,hPos,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hFac,← mul_one_sub, norm_mul,hPhiNorm,one_mul,← norm_neg,neg_sub]
      exact (Complex.norm_exp_sub_one_le (hz.trans (by linarith only [hδsmall]))).trans
        (by linarith only [hz,hδε,hε])
  have hDiff := hIntΦ.sub (hIntP.const_mul (c:ℂ))
  have hDom : Integrable (fun ω => ε/2+(B n).indicator (fun _ => K) ω) (μ n) :=
    (integrable_const (ε/2)).add ((integrable_const K).indicator hB)
  have hBound := (norm_integral_le_integral_norm (f := fun ω => φ n ω-(c:ℂ)*P n ω)).trans
    (integral_mono hDiff.norm hDom hClose)
  rw [integral_sub hIntΦ (hIntP.const_mul _),integral_const_mul,hPI,mul_one,
    integral_add (integrable_const (ε/2)) ((integrable_const K).indicator hB),integral_indicator hB,
    setIntegral_const] at hBound
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hBound
  change K * ((μ n) (B n)).toReal < ε/2 at hMassn
  change dist (∫ ω,φ n ω ∂μ n) (c:ℂ) < ε
  rw [dist_eq_norm]
  exact hBound.trans_lt (by rw [mul_comm ((μ n) (B n)).toReal K]; linarith only [hMassn])

end WP.Probability.SpineClassical
