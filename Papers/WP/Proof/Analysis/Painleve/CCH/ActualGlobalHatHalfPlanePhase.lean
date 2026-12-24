import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalHatBoundaryPhase

/-! Actual growth and axis calibration discharge the quadrant-based PL hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveMiddleClockPhase
open Complex Set Filter Metric MeasureTheory Asymptotics Bornology
open PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods
open PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic PainleveNativeLowerContour
open scoped _root_.Topology

def rotatedUpperPoint (z : ℂ) : ℂ := -2 / 3 + I * z

def rotatedHatExp (z : ℂ) : ℂ := exp (closedGlobalHat (rotatedUpperPoint z))

lemma rotatedUpperPoint_im (z : ℂ) : (rotatedUpperPoint z).im = z.re := by
  simp [rotatedUpperPoint]

lemma rotatedUpperPoint_real (x : ℝ) : rotatedUpperPoint (x : ℂ) = reflectionAxisPoint x := by
  unfold rotatedUpperPoint reflectionAxisPoint
  ring

lemma rotatedUpperPoint_imaginary (x : ℝ) :
    rotatedUpperPoint ((x : ℂ) * I) = ((-2 / 3 - x : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [rotatedUpperPoint]
  ring

lemma rotatedUpperPoint_norm_bounds (z : ℂ) :
    ‖rotatedUpperPoint z‖ ≤ ‖z‖ + 1 ∧ ‖z‖ ≤ ‖rotatedUpperPoint z‖ + 1 := by
  have hu := norm_add_le (-2 / 3 : ℂ) (I * z)
  have hl := norm_sub_le (rotatedUpperPoint z) (-2 / 3 : ℂ)
  have he : rotatedUpperPoint z - -2 / 3 = I * z := by unfold rotatedUpperPoint; ring
  rw [he] at hl
  norm_num only [norm_mul, norm_I, one_mul, norm_div, norm_neg, norm_ofNat] at hu hl
  have hu' : ‖rotatedUpperPoint z‖ ≤ 2 / 3 + ‖z‖ := by
    simpa only [rotatedUpperPoint, neg_div] using hu
  exact ⟨by linarith, by linarith⟩

lemma rotatedUpperPoint_infinity :
    Tendsto rotatedUpperPoint (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}) upperInfinity := by
  have hN : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hsN : Tendsto (fun z => ‖rotatedUpperPoint z‖)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [hN.eventually_ge_atTop (a + 1)] with z hz
    linarith [(rotatedUpperPoint_norm_bounds z).2]
  apply tendsto_inf.mpr
  constructor
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp hsN
  · apply tendsto_principal.mpr
    filter_upwards [show ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}, 0 < z.re from
      (show ∀ᶠ z : ℂ in 𝓟 {z : ℂ | 0 < z.re}, 0 < z.re by simp).filter_mono inf_le_right]
      with z hz
    simpa only [upperParameterDomain, mem_ofPred_eq, rotatedUpperPoint_im] using hz

lemma reflectionAxisPoint_infinity : Tendsto reflectionAxisPoint atTop upperInfinity := by
  have hN : Tendsto (fun y : ℝ => ‖reflectionAxisPoint y‖) atTop atTop := by
    apply tendsto_atTop_mono (fun y => ?_) tendsto_id
    change y ≤ ‖reflectionAxisPoint y‖
    simpa only [reflectionAxisPoint_im] using im_le_norm (reflectionAxisPoint y)
  apply tendsto_inf.mpr
  constructor
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp hN
  · apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simpa only [upperParameterDomain, mem_ofPred_eq, reflectionAxisPoint_im] using hy

/-- The actual normalized integral and Cardano cube give enough growth for each quadrant. -/
theorem globalHat_linear_growth :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℂ in upperInfinity, ‖globalOriginalHat s‖ ≤ B * ‖s‖ := by
  let M := ‖normalizedHatShape infinityRootConstant‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : ∀ᶠ s : ℂ in upperInfinity,
      ‖globalOriginalHat s / (infinityScale s ^ 2 * sqrt (infinityScale s))‖ ≤ M :=
    (actual_global_normalized_limits.2.norm.eventually_lt_const
      (by dsimp [M]; linarith)).mono (fun _ h => h.le)
  refine ⟨6 * M, by positivity, ?_⟩
  filter_upwards [hb, upperInfinity_memH, infinityScale_norm_tendsto.eventually_ge_atTop 1,
    upperInfinity_norm_tendsto.eventually_ge_atTop 1] with s hB hs ha hn
  have hD : 0 < ‖infinityScale s ^ 2 * sqrt (infinityScale s)‖ := norm_pos_iff.mpr
    (mul_ne_zero (pow_ne_zero 2 (infinityScale_ne_zero s))
      (complex_sqrt_ne_zero (infinityScale_ne_zero s)))
  rw [norm_div] at hB
  have hBound := (div_le_iff₀ hD).mp hB
  have hsq : ‖sqrt (infinityScale s)‖ ^ 2 = ‖infinityScale s‖ := by
    simpa only [norm_pow] using congrArg norm (lowerSqrt_square (infinityScale s))
  have hsqrt : ‖sqrt (infinityScale s)‖ ≤ ‖infinityScale s‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg (infinityScale s))]
  have hDen : ‖infinityScale s ^ 2 * sqrt (infinityScale s)‖ ≤ ‖cardanoQ s‖ := by
    rw [norm_mul, norm_pow, ← infinityScale_norm_cube hs]
    calc
      _ ≤ ‖infinityScale s‖ ^ 2 * ‖infinityScale s‖ := by gcongr
      _ = ‖infinityScale s‖ ^ 3 := by ring
  have hQ : ‖cardanoQ s‖ ≤ 6 * ‖s‖ := by
    have hh := norm_sub_le (cardanoQ s + 3 * s) (3 * s)
    rw [add_sub_cancel_right, norm_mul] at hh
    norm_num only [norm_ofNat] at hh
    linarith [cardanoQ_infinity_error hs]
  calc
    ‖globalOriginalHat s‖ ≤ M * ‖infinityScale s ^ 2 * sqrt (infinityScale s)‖ := hBound
    _ ≤ M * (6 * ‖s‖) := mul_le_mul_of_nonneg_left (hDen.trans hQ) hM.le
    _ = (6 * M) * ‖s‖ := by ring

/-- This separate axis control is essential: no order1 half-plane principle is asserted alone. -/
theorem actual_axis_hat_eventually_negative :
    ∀ᶠ y : ℝ in atTop, 0 < y ∧ (globalOriginalHat (reflectionAxisPoint y)).re < 0 := by
  have hK := globalOriginalSchwarz_infinity.comp reflectionAxisPoint_infinity
  have hIm : Tendsto (fun y => (globalOriginalSchwarz (reflectionAxisPoint y)).im)
      atTop (𝓝 infinitySchwarzValue.im) := Complex.continuous_im.continuousAt.tendsto.comp hK
  filter_upwards [eventually_gt_atTop (0 : ℝ), hIm.eventually (gt_mem_nhds infinityValue_im_neg)]
    with y hy hKy
  have hs : 0 < (reflectionAxisPoint y).im := by rwa [reflectionAxisPoint_im]
  have hR := globalSchwarz_static_reflection hs
  rw [reflectionAxisPoint_fixed] at hR
  have hre : (globalOriginalSchwarz (reflectionAxisPoint y)).re = 1 / 2 := by
    have hh := congrArg Complex.re hR
    simp only [sub_re, one_re, Complex.star_def, conj_re] at hh
    linarith
  have hH : globalOriginalHat (reflectionAxisPoint y) =
      globalOriginalSchwarz (reflectionAxisPoint y) * globalOriginalJ (reflectionAxisPoint y) := by
    rw [globalOriginalSchwarz, div_mul_cancel₀ _ (globalOriginalJ_ne_zero hs)]
  refine ⟨hy, ?_⟩
  rw [hH, mul_re, hre, globalJ_axis_equal_components hy]
  have hh := mul_neg_of_neg_of_pos (globalJ_axis_negative hy).1
    (show 0 < 1 / 2 - (globalOriginalSchwarz (reflectionAxisPoint y)).im by linarith)
  nlinarith

lemma rotatedHatExp_diffContOnCl : DiffContOnCl ℂ rotatedHatExp {z : ℂ | 0 < z.re} := by
  have hD : DiffContOnCl ℂ rotatedUpperPoint {z : ℂ | 0 < z.re} := by
    apply Differentiable.diffContOnCl
    unfold rotatedUpperPoint
    fun_prop
  have hMap : MapsTo rotatedUpperPoint {z : ℂ | 0 < z.re} upperParameterDomain := by
    intro z hz
    simpa only [upperParameterDomain, mem_ofPred_eq, rotatedUpperPoint_im] using hz
  have hC := closedGlobalHat_diffContOnCl.comp hD hMap
  exact ⟨hC.differentiableOn.cexp, hC.continuousOn.cexp⟩

lemma rotatedHatExp_growth :
    ∃ c < (2 : ℝ), ∃ B,
      rotatedHatExp =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}]
        fun z => Real.exp (B * ‖z‖ ^ c) := by
  obtain ⟨B, hB, hGrowth⟩ := globalHat_linear_growth
  refine ⟨1, by norm_num, 2 * B, IsBigO.of_bound' ?_⟩
  filter_upwards [rotatedUpperPoint_infinity.eventually hGrowth,
    (eventually_cobounded_le_norm (1 : ℝ)).filter_mono inf_le_left,
    show ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}, 0 < z.re from
      (show ∀ᶠ z : ℂ in 𝓟 {z : ℂ | 0 < z.re}, 0 < z.re by simp).filter_mono inf_le_right]
    with z hz hn hRe
  have hs : rotatedUpperPoint z ∈ upperParameterDomain := by
    simpa only [upperParameterDomain, mem_ofPred_eq, rotatedUpperPoint_im] using hRe
  rw [rotatedHatExp, norm_exp, closedGlobalHat_interior hs, Real.norm_eq_abs, Real.abs_exp,
    Real.rpow_one]
  apply Real.exp_le_exp.mpr
  calc
    (globalOriginalHat (rotatedUpperPoint z)).re ≤ ‖globalOriginalHat (rotatedUpperPoint z)‖ :=
      re_le_norm _
    _ ≤ B * ‖rotatedUpperPoint z‖ := hz
    _ ≤ (2 * B) * ‖z‖ := by
      nlinarith [mul_le_mul_of_nonneg_left (rotatedUpperPoint_norm_bounds z).1 hB.le]

lemma rotatedHatExp_axis_bound :
    IsBoundedUnder (· ≤ ·) atTop (fun y : ℝ => ‖rotatedHatExp (y : ℂ)‖) := by
  refine ⟨1, ?_⟩
  change ∀ᶠ y : ℝ in atTop, ‖rotatedHatExp (y : ℂ)‖ ≤ 1
  filter_upwards [actual_axis_hat_eventually_negative] with y hy
  have hs : reflectionAxisPoint y ∈ upperParameterDomain := by
    simpa only [upperParameterDomain, mem_ofPred_eq, reflectionAxisPoint_im] using hy.1
  rw [rotatedHatExp, rotatedUpperPoint_real, norm_exp, closedGlobalHat_interior hs]
  exact Real.exp_le_one_iff.mpr hy.2.le

/-- PL is applied with actual imaginary-boundary and positive-axis bounds, plus c=1<2. -/
theorem globalOriginalHat_re_nonpositive {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (globalOriginalHat s).re ≤ 0 := by
  let z : ℂ := -I * (s + 2 / 3)
  have hz : 0 < z.re := by
    have him : 0 < s.im := hs
    simpa [z, mul_re] using him
  have he : rotatedUpperPoint z = s := by
    unfold rotatedUpperPoint z
    simp only [← mul_assoc, mul_neg, I_mul_I]
    ring
  have hb (x : ℝ) : ‖rotatedHatExp ((x : ℂ) * I)‖ ≤ 1 := by
    rw [rotatedHatExp, rotatedUpperPoint_imaginary, norm_exp]
    exact Real.exp_le_one_iff.mpr (closedGlobalHat_real_re_nonpositive _)
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real
    rotatedHatExp_diffContOnCl rotatedHatExp_growth rotatedHatExp_axis_bound hb hz.le
  rw [rotatedHatExp, he, norm_exp, closedGlobalHat_interior hs] at h
  exact Real.exp_le_one_iff.mp h

/-- The strict inequality follows from maximum modulus and one actual negative axis point. -/
theorem globalOriginalHat_re_negative {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (globalOriginalHat s).re < 0 := by
  by_contra! hge
  have hzero : (globalOriginalHat s).re = 0 :=
    le_antisymm (globalOriginalHat_re_nonpositive hs) hge
  let f : ℂ → ℂ := fun q => exp (globalOriginalHat q)
  have hd : DifferentiableOn ℂ f upperParameterDomain :=
    globalOriginalHat_analytic.differentiableOn.cexp
  have hmax : IsMaxOn (norm ∘ f) upperParameterDomain s := by
    intro q hq
    dsimp [f]
    rw [norm_exp, norm_exp, hzero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (globalOriginalHat_re_nonpositive hq)
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn globalH_convex.isPreconnected
    globalH_open hd hs hmax
  obtain ⟨y, hy, hneg⟩ := actual_axis_hat_eventually_negative.exists
  have hpoint : reflectionAxisPoint y ∈ upperParameterDomain := by
    simpa only [upperParameterDomain, mem_ofPred_eq, reflectionAxisPoint_im] using hy
  have he := hconst hpoint
  dsimp [f] at he
  rw [norm_exp, norm_exp, hzero, Real.exp_zero] at he
  exact (Real.exp_lt_one_iff.mpr hneg).ne he

end WP.Analysis.PainleveMiddleClockPhase
