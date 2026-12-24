import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.VanishingJumpReduction
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.BoundedGaussianLimit

/-! Terminal Gaussian characteristic convergence under an L¹ maximum-jump condition. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

lemma measureReal_union_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (S T : (n : ℕ) → Set (Ω n))
    (hS : Tendsto (fun n => (μ n).real (S n)) atTop (𝓝 0))
    (hT : Tendsto (fun n => (μ n).real (T n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real (S n∪T n)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_union_le (S n) (T n))
  simpa only [add_zero] using hS.add hT

/-- Transfer optional-bracket concentration across a vanishing cutoff error. -/
theorem optional_bracket_concentration_transfer {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (M Y : (n : ℕ) → ℕ → Ω n → ℝ) (K : ℕ → ℕ) (v : ℝ)
    (r : ℕ → ℝ) (J E : (n : ℕ) → Ω n → ℝ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hE₀ : ∀ n ω, 0 ≤ E n ω)
    (hErr : ∀ n ω, J n ω ≤ r n →
      |rowOptionalBracket (Y n) (K n) ω-rowOptionalBracket (M n) (K n) ω| ≤ 3*r n*E n ω)
    (hA : Tendsto (fun n => (μ n).real {ω | r n < J n ω}) atTop (𝓝 0))
    (hB : ∀ δ > 0, Tendsto (fun n => (μ n).real {ω | δ < E n ω}) atTop (𝓝 0))
    (hV : ∀ δ > 0, Tendsto (fun n => (μ n).real
      {ω | δ < |rowOptionalBracket (M n) (K n) ω-v|}) atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun n => (μ n).real
      {ω | δ < |rowOptionalBracket (Y n) (K n) ω-v|}) atTop (𝓝 0) := by
  intro δ hδ
  let A (n : ℕ) : Set (Ω n) := {ω | r n < J n ω}
  let B (δ : ℝ) (n : ℕ) : Set (Ω n) := {ω | δ < E n ω}
  let W (n : ℕ) : Set (Ω n) := {ω | δ/2 < |rowOptionalBracket (M n) (K n) ω-v|}
  have hW := hV (δ/2) (by positivity)
  have hT := measureReal_union_tendsto_zero μ (fun n => A n∪B (δ/6) n) W
    (measureReal_union_tendsto_zero μ A (B (δ/6)) hA (hB (δ/6) (by positivity))) hW
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hT
  filter_upwards [hr₀.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with n hRn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  by_contra h
  have hA' : J n ω ≤ r n := le_of_not_gt (fun hJ' => h (Or.inl (Or.inl hJ')))
  have hB' : E n ω ≤ δ/6 := le_of_not_gt (fun hE' => h (Or.inl (Or.inr hE')))
  have hW' : |rowOptionalBracket (M n) (K n) ω-v| ≤ δ/2 := le_of_not_gt (fun hV' => h (Or.inr hV'))
  have hErr' := hErr n ω hA'
  have hShort : 3*r n*E n ω ≤ δ/2 := by
    have hh := mul_le_mul hRn.le hB' (hE₀ n ω) zero_le_one
    nlinarith only [hh]
  have hh := (abs_sub_le (rowOptionalBracket (Y n) (K n) ω) (rowOptionalBracket (M n) (K n) ω) v).trans
    (add_le_add (hErr'.trans hShort) hW')
  exact (not_lt_of_ge (hh.trans_eq (by ring))) hω

/-- The genuine terminal characteristic function with the Whitt (L^1)
maximum-jump hypothesis and the original observed optional bracket. -/
theorem martingale_terminal_characteristic_limit {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n, Martingale (M n) (F n) (μ n))
    (N : ℕ → ℕ) (h₀ : ∀ n ω, M n 0 ω = 0)
    (J : (n : ℕ) → Ω n → ℝ) (hJ : ∀ n, Integrable (J n) (μ n)) (hJ₀ : ∀ n ω, 0 ≤ J n ω)
    (hD : ∀ n i, i < N n → ∀ ω, |rowIncrement (M n) i ω| ≤ J n ω)
    (hJlim : Tendsto (fun n => ∫ ω,J n ω ∂μ n) atTop (𝓝 0))
    (v : ℝ) (hv : 0 ≤ v)
    (hV : ∀ δ > 0, Tendsto (fun n => (μ n).real
      {ω | δ < |rowOptionalBracket (M n) (N n) ω-v|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I*(M n (N n) ω:ℂ)) ∂μ n)
      atTop (𝓝 ((Real.exp (-v/2):ℝ):ℂ)) := by
  classical
  obtain ⟨r,Y,E,hr₀,hr,hYM,hY₀,hYjump,hEint,hE₀,hErr,hA,hB⟩ :=
    exists_bounded_row_approximation μ F M hM N h₀ J hJ hJ₀ hD hJlim
  let A (n : ℕ) : Set (Ω n) := {ω | r n < J n ω}
  let B (δ : ℝ) (n : ℕ) : Set (Ω n) := {ω | δ < E n ω}
  have hVY (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => (μ n).real
      {ω | δ < |rowOptionalBracket (Y n) (N n) ω-v|}) atTop (𝓝 0) := by
    exact optional_bracket_concentration_transfer μ M Y N v r J E hr₀ hE₀
      (fun n ω h => (hErr n ω h (N n) le_rfl).2) hA hB hV δ hδ
  have hYlim := bounded_martingale_terminal_characteristic_limit μ F Y hYM N hY₀ (fun n => 2*r n)
    (fun n => mul_nonneg (by norm_num) (hr n).le) (by simpa only [mul_zero] using hr₀.const_mul 2)
    (fun n i _ ω => hYjump n i ω) v hv hVY
  let φ (n : ℕ) (ω : Ω n) := Complex.exp (Complex.I*(M n (N n) ω:ℂ))
  let ψ (n : ℕ) (ω : Ω n) := Complex.exp (Complex.I*(Y n (N n) ω:ℂ))
  have hMeas (n : ℕ) : Measurable (φ n) ∧ Measurable (ψ n) := by
    constructor
    · exact Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (((hM n).stronglyMeasurable _).mono ((F n).le _)).measurable))
    · exact Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (((hYM n).stronglyMeasurable _).mono ((F n).le _)).measurable))
  have hNorm (n : ℕ) (ω : Ω n) : ‖φ n ω‖ = 1 ∧ ‖ψ n ω‖ = 1 := by
    simp [φ,ψ,Complex.norm_exp,Complex.mul_re]
  have hInt (n : ℕ) : Integrable (φ n) (μ n) ∧ Integrable (ψ n) (μ n) :=
    ⟨Integrable.of_bound (hMeas n).1.aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hNorm n ω).1.le),
      Integrable.of_bound (hMeas n).2.aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hNorm n ω).2.le)⟩
  have hConv : Tendsto (fun n => (∫ ω,φ n ω ∂μ n)-(∫ ω,ψ n ω ∂μ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := min (1:ℝ) (ε/8)
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    let T (n : ℕ) := A n∪B δ n
    have hT := measureReal_union_tendsto_zero μ A (B δ) hA (hB δ hδ)
    have hl := hT.const_mul 2
    rw [mul_zero] at hl
    apply eventually_atTop.mp
    filter_upwards [hl.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))] with n hn
    have hAm : NullMeasurableSet (A n) (μ n) :=
      nullMeasurableSet_lt measurable_const.aemeasurable (hJ n).aemeasurable
    have hBm : NullMeasurableSet (B δ n) (μ n) := by
      have hm := (hEint n).aemeasurable
      exact nullMeasurableSet_lt measurable_const.aemeasurable hm
    have hTm : NullMeasurableSet (T n) (μ n) := hAm.union hBm
    obtain ⟨U,hUm,hEqU⟩ := hTm
    have hU : U =ᵐ[μ n] T n := hEqU.symm
    have hNormDiff : ∀ᵐ ω ∂μ n, ‖φ n ω-ψ n ω‖ ≤ ε/2+U.indicator (fun _ => (2:ℝ)) ω := by
      filter_upwards [hU] with ω hUω
      by_cases ht : ω ∈ U
      · rw [indicator_of_mem ht]
        exact (norm_sub_le _ _).trans (by rw [(hNorm n ω).1,(hNorm n ω).2]; linarith)
      · rw [indicator_of_notMem ht,add_zero]
        have hT' : ω ∉ T n := fun h => ht (by exact hUω.mpr h)
        have hJ' : J n ω ≤ r n := le_of_not_gt (fun h => hT' (Or.inl h))
        have hE' : E n ω ≤ δ := le_of_not_gt (fun h => hT' (Or.inr h))
        have hD' := ((hErr n ω hJ' (N n) le_rfl).1).trans hE'
        let z : ℂ := Complex.I*((Y n (N n) ω-M n (N n) ω : ℝ):ℂ)
        have hz : ‖z‖ ≤ δ := by
          simp only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
          exact hD'
        have he : ψ n ω = φ n ω * Complex.exp z := by
          dsimp only [φ,ψ,z]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [he,← mul_one_sub,norm_mul,(hNorm n ω).1,one_mul,← norm_neg,neg_sub]
        exact (Complex.norm_exp_sub_one_le (hz.trans (min_le_left _ _))).trans
          (by have := (min_le_right (1:ℝ) (ε/8)); linarith only [hz,this,hε])
    have hIntDiff := (hInt n).1.sub (hInt n).2
    have hBound := (norm_integral_le_integral_norm (f := fun ω => φ n ω-ψ n ω)).trans
      (integral_mono_ae hIntDiff.norm ((integrable_const (ε/2)).add
        ((integrable_const 2).indicator hUm)) hNormDiff)
    rw [integral_sub (hInt n).1 (hInt n).2,integral_add' (integrable_const (ε/2))
      ((integrable_const 2).indicator hUm),integral_indicator hUm,setIntegral_const] at hBound
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hBound
    have hMeasure : μ n U = μ n (T n) := measure_congr hU
    rw [hMeasure] at hBound
    rw [dist_eq_norm,sub_zero]
    change 2*((μ n) (T n)).toReal < ε/2 at hn
    exact hBound.trans_lt (by rw [mul_comm ((μ n) (T n)).toReal 2]; linarith only [hn])
  convert hConv.add hYlim using 1
  · funext n
    dsimp only [φ,ψ]
    ring
  · simp

end WP.Probability.SpineClassical
