import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerPrintedPrecision
import Papers.WP.Proof.Analysis.Painleve.GIKM.ConditionalActualGIKMData

/-! Actual normalization on closed spectral cones.
The numerical Stokes limit remains conditional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralConeActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open PainleveVerticalActual PainleveLowerActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma conePhase_zero_im (φ : ℝ) :
    (conePhase 0 φ).im = (4 / 5 : ℝ) * Real.sin (5 * φ / 2) := by
  simp [conePhase, coneRootUnit_fifth, Complex.exp_im, Complex.mul_im]

lemma conePhase_zero_norm (φ : ℝ) : ‖conePhase 0 φ‖ = 4 / 5 := by
  simp [conePhase, norm_pow, coneRootUnit_norm]

/-- A single positive margin works for BOTH angular compacta, with the original complex x. -/
lemma exists_uniform_cone_margin {δ : ℝ} (hδ : 0 < δ) (_hδπ : δ < Real.pi / 5) :
    ∃ m d : ℝ, 0 < m ∧ 0 < d ∧ ∀ e : ℂ, ‖e‖ < d →
      ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
        m / 2 < (conePhase e φ).im ∧ m / 2 < -(conePhase e (-φ)).im ∧
          ‖conePhase e φ‖ < 2 ∧ ‖conePhase e (-φ)‖ < 2 := by
  have hcont : Continuous (fun φ : ℝ => (conePhase 0 φ).im) := by
    unfold conePhase coneRootUnit
    fun_prop
  obtain ⟨m, hm, hmin⟩ :=
    (isCompact_Icc : IsCompact (Icc δ (2 * Real.pi / 5 - δ))).exists_forall_le'
    hcont.continuousOn
    (a := 0) (fun φ hφ => by
      rw [conePhase_zero_im]
      exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hφ.1]) (by linarith [hφ.2])))
  have he : ∀ᶠ e : ℂ in 𝓝 0,
      ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
        m / 2 < (conePhase e φ).im ∧ m / 2 < -(conePhase e (-φ)).im ∧
          ‖conePhase e φ‖ < 2 ∧ ‖conePhase e (-φ)‖ < 2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro φ hφ
    have hc : ContinuousAt (fun p : ℂ × ℝ => conePhase p.1 p.2) (0, φ) :=
      conePhase_continuous.continuousAt
    have hn : ContinuousAt (fun p : ℂ × ℝ => conePhase p.1 (-p.2)) (0, φ) := by
      unfold conePhase coneRootUnit
      fun_prop
    have hneg : -(conePhase 0 (-φ)).im = (conePhase 0 φ).im := by
      simp only [conePhase_zero_im, mul_neg, neg_div, Real.sin_neg]
      ring
    have hp : m / 2 < (conePhase 0 φ).im := by linarith [hmin φ hφ]
    have hq : m / 2 < -(conePhase 0 (-φ)).im := by rw [hneg]; exact hp
    have h1 := (Complex.continuous_im.continuousAt.comp hc).eventually (Ioi_mem_nhds hp)
    have h2 := (Complex.continuous_im.continuousAt.comp hn).neg.eventually (Ioi_mem_nhds hq)
    have h3 := hc.norm.eventually (Iio_mem_nhds
      (show ‖conePhase 0 φ‖ < (2 : ℝ) by rw [conePhase_zero_norm]; norm_num))
    have h4 := hn.norm.eventually (Iio_mem_nhds
      (show ‖conePhase 0 (-φ)‖ < (2 : ℝ) by rw [conePhase_zero_norm]; norm_num))
    filter_upwards [h1, h2, h3, h4] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨m, d, hm, hd, fun e he =>
    hball (by simpa only [mem_ball, dist_zero_right] using he)⟩

lemma spectralConeRay_square (t φ : ℝ) :
    ((t : ℂ) * coneRootUnit φ) ^ 2 = spectralConeRay (t ^ 2) φ := by
  rw [mul_pow, coneRootUnit_square, ← Complex.ofReal_pow]
  rfl

lemma spectralConeRay_norm {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖spectralConeRay r φ‖ = r := by
  simp [spectralConeRay, Complex.norm_exp, Complex.mul_re, abs_of_nonneg hr]

/-- Exact upper/lower closed spectral cones enter the original phase domains uniformly in angle. -/
theorem spectralCone_geometry {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (k : ℤ) (x : ℂ) (M : ℝ),
      ∀ᶠ r : ℝ in atTop, ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
        (verticalRadius k x < (infinityTheta x (spectralConeRay r φ)).im ∧
          M ≤ ‖infinityTheta x (spectralConeRay r φ)‖ ∧
          η * ‖infinityTheta x (spectralConeRay r φ)‖ ≤
            (infinityTheta x (spectralConeRay r φ)).im) ∧
        (verticalRadius k x < -(infinityTheta x (spectralConeRay r (-φ))).im ∧
          M ≤ ‖infinityTheta x (spectralConeRay r (-φ))‖ ∧
          η * ‖infinityTheta x (spectralConeRay r (-φ))‖ ≤
            -(infinityTheta x (spectralConeRay r (-φ))).im) := by
  obtain ⟨m, d, hm, hd, hmargin⟩ := exists_uniform_cone_margin hδ hδπ
  let η := min 1 (m / 8)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηm : η ≤ m / 8 := min_le_right _ _
  refine ⟨η, hη, hη1, ?_⟩
  intro k x M
  have he := (cone_parameter_tendsto x).eventually (Metric.ball_mem_nhds (0 : ℂ) hd)
  have hlarge : Tendsto (fun t : ℝ => t ^ 5 * (m / 2)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).atTop_mul_const (by positivity)
  have ht : ∀ᶠ t : ℝ in atTop, ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
      (verticalRadius k x < (infinityTheta x (spectralConeRay (t ^ 2) φ)).im ∧
        M ≤ ‖infinityTheta x (spectralConeRay (t ^ 2) φ)‖ ∧
        η * ‖infinityTheta x (spectralConeRay (t ^ 2) φ)‖ ≤
          (infinityTheta x (spectralConeRay (t ^ 2) φ)).im) ∧
      (verticalRadius k x < -(infinityTheta x (spectralConeRay (t ^ 2) (-φ))).im ∧
        M ≤ ‖infinityTheta x (spectralConeRay (t ^ 2) (-φ))‖ ∧
        η * ‖infinityTheta x (spectralConeRay (t ^ 2) (-φ))‖ ≤
          -(infinityTheta x (spectralConeRay (t ^ 2) (-φ))).im) := by
    filter_upwards [he, eventually_gt_atTop (0 : ℝ),
      hlarge.eventually_gt_atTop (max (verticalRadius k x) M)] with t he ht hbig
    intro φ hφ
    have hmarg := hmargin (x / (t : ℂ) ^ 4)
      (by simpa only [mem_ball, dist_zero_right] using he) φ hφ
    have ha : |φ| < 2 * Real.pi / 5 :=
      abs_lt.mpr ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hn : |-φ| < 2 * Real.pi / 5 := by simpa only [abs_neg] using ha
    have hp := cone_square_theta x ht ha
    have hq := cone_square_theta x ht hn
    rw [spectralConeRay_square] at hp hq
    have ht5 : 0 < t ^ 5 := pow_pos ht 5
    have hnorm (a : ℝ) :
        ‖((t ^ 5 : ℝ) : ℂ) * conePhase (x / (t : ℂ) ^ 4) a‖ =
          t ^ 5 * ‖conePhase (x / (t : ℂ) ^ 4) a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht5]
    rw [hp, hq, hnorm, hnorm]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, ← mul_neg]
    have hnum {v : ℂ} {b : ℝ} (hb : m / 2 < b) (hbv : b ≤ ‖v‖) (hv : ‖v‖ < 2) :
        verticalRadius k x < t ^ 5 * b ∧ M ≤ t ^ 5 * ‖v‖ ∧
          η * (t ^ 5 * ‖v‖) ≤ t ^ 5 * b := by
      have hmb : t ^ 5 * (m / 2) < t ^ 5 * b := mul_lt_mul_of_pos_left hb ht5
      have hbn : t ^ 5 * b ≤ t ^ 5 * ‖v‖ := mul_le_mul_of_nonneg_left hbv ht5.le
      have hηv : η * ‖v‖ ≤ b := by nlinarith
      refine ⟨(le_max_left _ _).trans_lt (hbig.trans hmb),
        (le_max_right _ _).trans (hbig.le.trans (hmb.le.trans hbn)), ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hηv ht5.le]
    exact ⟨hnum hmarg.1 (le_abs_self _ |>.trans (abs_im_le_norm _)) hmarg.2.2.1,
      hnum hmarg.2.1 (neg_le_abs _ |>.trans (abs_im_le_norm _)) hmarg.2.2.2⟩
  have hr := ht.filter_mono Real.tendsto_sqrt_atTop
  filter_upwards [hr, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Real.sq_sqrt hr0] using hr

/-- The actual ordered exponential normalization; no linear connection entry is substituted. -/
def actualUpperSpectralNormalization (k : ℤ) (x lam : ℂ) : Mat2 :=
  branchGaugeInv lam * actualEntireMatrix k x lam * phaseDiagonal (-infinityTheta x lam)

def actualLowerSpectralNormalization (k : ℤ) (x lam : ℂ) : Mat2 :=
  branchGaugeInv lam * actualLowerEntireMatrix k x lam * phaseDiagonal (-infinityTheta x lam)

/-- The SAME two frames have the printed two coefficients on the stated literal lambda cones.
The constants depend on k,x,delta and are uniform in the entire closed angle interval. -/
theorem actual_spectral_closed_cone_second_precision (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ r : ℝ, T ≤ r →
      ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
        ‖actualUpperSpectralNormalization k x (spectralConeRay r φ) -
          printedSecondPolynomial k x (spectralConeRay r φ)‖ ≤ C * r ^ (-3 / 2 : ℝ) ∧
        ‖actualLowerSpectralNormalization k x (spectralConeRay r (-φ)) -
          printedSecondPolynomial k x (spectralConeRay r (-φ))‖ ≤ C * r ^ (-3 / 2 : ℝ) := by
  obtain ⟨η, hη, hη1, hgeom⟩ := spectralCone_geometry hδ hδπ
  obtain ⟨Cu, Tu, hCu, _hTu, hu⟩ := exists_actual_printed_second_precision k hx η hη hη1
  obtain ⟨Cl, Tl, hCl, _hTl, hl⟩ := exists_actual_lower_printed_second_precision k hx η hη hη1
  have hlarge := hgeom k x (max Tu Tl)
  have hinv := actualPhaseInverse_closed_cone_eventually x hδ hδπ
  have hfinal : ∀ᶠ r : ℝ in atTop, ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
      ‖actualUpperSpectralNormalization k x (spectralConeRay r φ) -
        printedSecondPolynomial k x (spectralConeRay r φ)‖ ≤
          (Cu + Cl) * r ^ (-3 / 2 : ℝ) ∧
      ‖actualLowerSpectralNormalization k x (spectralConeRay r (-φ)) -
        printedSecondPolynomial k x (spectralConeRay r (-φ))‖ ≤
          (Cu + Cl) * r ^ (-3 / 2 : ℝ) := by
    filter_upwards [hlarge, hinv, eventually_ge_atTop (0 : ℝ)] with r hg hi hr
    intro φ hφ
    have hp := (hg φ hφ).1
    have hn := (hg φ hφ).2
    let wp : VerticalDomain k x := ⟨infinityTheta x (spectralConeRay r φ), hp.1⟩
    let wn : LowerDomain k x := ⟨infinityTheta x (spectralConeRay r (-φ)), hn.1⟩
    have hpi : actualPhaseInverse x (wp : ℂ) = spectralConeRay r φ :=
      hi φ ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
    have hni : actualPhaseInverse x (wn : ℂ) = spectralConeRay r (-φ) :=
      hi (-φ) ⟨by linarith [hφ.2], by linarith [hφ.1, Real.pi_pos]⟩
    have hup := hu wp ((le_max_left _ _).trans hp.2.1) hp.2.2
    have hlow := hl wn ((le_max_right _ _).trans hn.2.1) hn.2.2
    rw [hpi, spectralConeRay_norm hr] at hup
    rw [hni, spectralConeRay_norm hr] at hlow
    constructor
    · exact hup.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr _))
    · exact hlow.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr _))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hfinal
  exact ⟨Cu + Cl, max T 1, add_pos hCu hCl, lt_max_of_lt_right zero_lt_one,
    fun r hr => hT r ((le_max_left _ _).trans hr)⟩


lemma printed_first_of_second_bound (k : ℤ) (x lam : ℂ) (N : Mat2) {r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hlam : ‖lam‖ = r)
    (hb : ‖N - printedSecondPolynomial k x lam‖ ≤ C * r ^ (-3 / 2 : ℝ)) :
    ‖N - (1 - (branchRoot lam)⁻¹ • (actualKapaevH k x • sigma3))‖ ≤
      (C + ‖((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
        (actualKapaevY k x / 2) • sigma1‖) * r ^ (-1 : ℝ) := by
  let B : Mat2 := ((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
    (actualKapaevY k x / 2) • sigma1
  have heq : N - (1 - (branchRoot lam)⁻¹ • (actualKapaevH k x • sigma3)) =
      (N - printedSecondPolynomial k x lam) + lam⁻¹ • B := by
    dsimp [printedSecondPolynomial, B]
    abel
  have hp : r ^ (-3 / 2 : ℝ) ≤ r ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  rw [heq]
  calc
    _ ≤ ‖N - printedSecondPolynomial k x lam‖ + ‖lam⁻¹ • B‖ := norm_add_le _ _
    _ ≤ C * r ^ (-3 / 2 : ℝ) + r ^ (-1 : ℝ) * ‖B‖ := by
      rw [norm_smul, norm_inv, hlam, Real.rpow_neg_one]
      exact add_le_add hb le_rfl
    _ ≤ C * r ^ (-1 : ℝ) + r ^ (-1 : ℝ) * ‖B‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hp hC) le_rfl
    _ = _ := by dsimp [B]; ring

/-- Printed (2.3), with the SAME H, on exactly the same two literal closed cones. -/
theorem actual_spectral_closed_cone_first_precision (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ r : ℝ, T ≤ r →
      ∀ φ ∈ Icc δ (2 * Real.pi / 5 - δ),
        ‖actualUpperSpectralNormalization k x (spectralConeRay r φ) -
          (1 - (branchRoot (spectralConeRay r φ))⁻¹ • (actualKapaevH k x • sigma3))‖ ≤
            C * r ^ (-1 : ℝ) ∧
        ‖actualLowerSpectralNormalization k x (spectralConeRay r (-φ)) -
          (1 - (branchRoot (spectralConeRay r (-φ)))⁻¹ • (actualKapaevH k x • sigma3))‖ ≤
            C * r ^ (-1 : ℝ) := by
  obtain ⟨C, T, hC, hT, hsecond⟩ := actual_spectral_closed_cone_second_precision k hx hδ hδπ
  let B : Mat2 := ((actualKapaevH k x) ^ 2 / 2) • (1 : Mat2) +
    (actualKapaevY k x / 2) • sigma1
  refine ⟨C + ‖B‖, max T 1, by linarith [norm_nonneg B],
    hT.trans_le (le_max_left _ _), ?_⟩
  intro r hr φ hφ
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hsecond := hsecond r ((le_max_left _ _).trans hr) φ hφ
  exact ⟨printed_first_of_second_bound k x _ _ hr1 hC.le
      (spectralConeRay_norm (zero_le_one.trans hr1) φ) hsecond.1,
    printed_first_of_second_bound k x _ _ hr1 hC.le
      (spectralConeRay_norm (zero_le_one.trans hr1) (-φ)) hsecond.2⟩

end WP.Analysis.PainleveSpectralConeActual

namespace WP.Analysis.PainleveOrderedJumpActual
open Complex Set Filter PainleveGIKMActual PainleveCCHActual PainleveConditionalGIKM
open WP.External.PainleveAnalytic
open scoped Topology

/-- Phi of the actual original-coordinate scalar family. A is exactly 8 sqrt(3)/5. -/
def actualOrderedPhi (Z : ℝ) : ℂ :=
  (family 1 (Z : ℂ) - family 0 (Z : ℂ)) /
    (exp (-((PainleveNativeActual.action * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
      (Real.rpow Z (-1 / 8) : ℂ))

/-- Symbolic limit only: Pi is the nonlinear CCH multiplier, not the spectral S10. -/
theorem actualOrderedPhi_tendsto : Tendsto actualOrderedPhi atTop (𝓝 piStokesMultiplier) := by
  obtain ⟨C, R, hC, _hR, hlead⟩ := ordered_family_leading_symbolic
  have hdec : Tendsto (fun Z : ℝ => ‖piStokesMultiplier‖ * C * Z ^ (-5 / 4 : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, show (-(5 / 4 : ℝ)) = (-5 / 4 : ℝ) by ring] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul
        (‖piStokesMultiplier‖ * C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hdec
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with Z hZR hZ
  have hbase : exp (-((PainleveNativeActual.action * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
      (Real.rpow Z (-1 / 8) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hZ _).ne')
  have heq : actualOrderedPhi Z - piStokesMultiplier = piStokesMultiplier *
      ((family 1 (Z : ℂ) - family 0 (Z : ℂ)) /
        (piStokesMultiplier * exp
          (-((PainleveNativeActual.action * Real.rpow Z (5 / 4) : ℝ) : ℂ)) *
            (Real.rpow Z (-1 / 8) : ℂ)) - 1) := by
    have hz := (mul_ne_zero_iff.mp hbase).2
    unfold actualOrderedPhi
    field_simp [hz, piStokesMultiplier_ne_zero]
  rw [heq, norm_mul]
  have hh := mul_le_mul_of_nonneg_left (hlead Z hZR) (norm_nonneg piStokesMultiplier)
  simpa only [Real.rpow_eq_pow, mul_assoc] using hh

/-- Exact equivalence of two still open numerical claims; no evaluation of either is supplied. -/
theorem actualOrderedPhi_numeric_limit_iff :
    Tendsto actualOrderedPhi atTop (𝓝 (-S₁)) ↔
      actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ) := by
  constructor
  · intro h
    exact actual_numerical_stokes_iff.mpr (tendsto_nhds_unique actualOrderedPhi_tendsto h)
  · intro h
    simpa only [actual_numerical_stokes_iff.mp h] using actualOrderedPhi_tendsto

/-- A numerical Phi-limit proof would feed the original same-family producer conditionally. -/
def conditionalActualGIKMDataOfPhi
    (hPhi : Tendsto actualOrderedPhi atTop (𝓝 (-S₁))) : GIKMData :=
  conditionalActualGIKMData (actualOrderedPhi_numeric_limit_iff.mp hPhi)

lemma conditionalActualGIKMDataOfPhi_family
    (hPhi : Tendsto actualOrderedPhi atTop (𝓝 (-S₁))) :
    (conditionalActualGIKMDataOfPhi hPhi).u = family := rfl

end WP.Analysis.PainleveOrderedJumpActual
