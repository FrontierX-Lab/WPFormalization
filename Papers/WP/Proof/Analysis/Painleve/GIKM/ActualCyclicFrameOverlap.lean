import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameLimits
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRotatedFrameUniqueness

/-! Neighboring rotated frames are compared on the same angular sector
with the original lifted spectral gauge. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set Filter
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

lemma liftedSpectralGaugeInv_det {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Matrix.det (liftedSpectralGaugeInv r θ) = -1 := by
  rw [liftedSpectralGaugeInv, Matrix.det_mul, infinityUnit_det, Matrix.det_fin_two]
  simp [liftedSpectralQuarter_ne_zero hr θ]

private lemma liftedFrameNormalization_det {F : ℂ → Mat2}
    (hF : ∀ lam : ℂ, Matrix.det (F lam) = -1) (x : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Matrix.det (liftedFrameNormalization F x r θ) = 1 := by
  rw [liftedFrameNormalization, Matrix.det_mul, Matrix.det_mul, liftedSpectralGaugeInv_det hr,
    hF, phaseDiagonal_det]
  norm_num

private lemma liftedFrameNormalization_connection {F F' : ℂ → Mat2} (C : Mat2)
    (hC : ∀ lam : ℂ, F' lam = F lam * C) (x : ℂ) (r θ : ℝ) :
    liftedFrameNormalization F' x r θ = liftedFrameNormalization F x r θ *
      (phaseDiagonal (liftedSpectralPhase x r θ) * C *
        phaseDiagonal (-liftedSpectralPhase x r θ)) := by
  let w := liftedSpectralPhase x r θ
  let H := liftedSpectralGaugeInv r θ * F (spectralConeRay r θ)
  unfold liftedFrameNormalization
  rw [hC]
  change _ = (H * phaseDiagonal (-w)) * (phaseDiagonal w * C * phaseDiagonal (-w))
  rw [← mul_assoc (H * phaseDiagonal (-w)) _ _, ← mul_assoc (H * phaseDiagonal (-w)) _ _,
    mul_assoc H (phaseDiagonal (-w)) (phaseDiagonal w), (phaseDiagonal_inverse w).2,
    mul_one, mul_assoc (liftedSpectralGaugeInv r θ) (F (spectralConeRay r θ)) C]

/-- Two entire frames of the same actual spectral equation coincide as
soon as the same lifted normalization approaches the identity on two
tails with opposite real phases. -/
theorem actualEntireFrames_eq_of_lifted_limits_for_member {F G : ℂ → Mat2}
    (k : ℤ) (x : ℂ)
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA k z x * F z) z)
    (hG : ∀ z : ℂ, HasDerivAt G (actualLaxA k z x * G z) z)
    (hd : ∀ z : ℂ, Matrix.det (F z) = -1)
    {r : ℝ → ℝ} (hr : ∀ᶠ t in atTop, 0 < r t) {a b : ℝ}
    (hp : Tendsto (fun t => (liftedSpectralPhase x (r t) a).re) atTop atTop)
    (hn : Tendsto (fun t => -(liftedSpectralPhase x (r t) b).re) atTop atTop)
    (hFp : Tendsto (fun t => liftedFrameNormalization F x (r t) a) atTop (𝓝 1))
    (hGp : Tendsto (fun t => liftedFrameNormalization G x (r t) a) atTop (𝓝 1))
    (hFn : Tendsto (fun t => liftedFrameNormalization F x (r t) b) atTop (𝓝 1))
    (hGn : Tendsto (fun t => liftedFrameNormalization G x (r t) b) atTop (𝓝 1)) :
    F = G := by
  let C := (-Matrix.adjugate (F 0)) * G 0
  have hC (z : ℂ) : G z = F z * C :=
    actualSpectralSolution_connection_from_initial k x hF hG (hd 0) z
  have hphase (θ : ℝ)
      (hF' : Tendsto (fun t => liftedFrameNormalization F x (r t) θ) atTop (𝓝 1))
      (hG' : Tendsto (fun t => liftedFrameNormalization G x (r t) θ) atTop (𝓝 1)) :
      Tendsto (fun t => phaseDiagonal (liftedSpectralPhase x (r t) θ) * C *
        phaseDiagonal (-liftedSpectralPhase x (r t) θ)) atTop (𝓝 1) := by
    apply tendsto_phase_conjugation_of_normalized_frames C hF' hG'
      (hr.mono (fun t ht => liftedFrameNormalization_det hd x ht θ))
    exact Eventually.of_forall fun t => liftedFrameNormalization_connection C hC x (r t) θ
  have hc := phase_conjugation_eq_one_of_opposite_tails C hp hn (hphase a hFp hGp) (hphase b hFn hGn)
  funext z
  rw [hC z, hc, mul_one]

theorem actualEntireFrames_eq_of_lifted_limits {F G : ℂ → Mat2} (x : ℂ)
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA 0 z x * F z) z)
    (hG : ∀ z : ℂ, HasDerivAt G (actualLaxA 0 z x * G z) z)
    (hd : ∀ z : ℂ, Matrix.det (F z) = -1)
    {r : ℝ → ℝ} (hr : ∀ᶠ t in atTop, 0 < r t) {a b : ℝ}
    (hp : Tendsto (fun t => (liftedSpectralPhase x (r t) a).re) atTop atTop)
    (hn : Tendsto (fun t => -(liftedSpectralPhase x (r t) b).re) atTop atTop)
    (hFp : Tendsto (fun t => liftedFrameNormalization F x (r t) a) atTop (𝓝 1))
    (hGp : Tendsto (fun t => liftedFrameNormalization G x (r t) a) atTop (𝓝 1))
    (hFn : Tendsto (fun t => liftedFrameNormalization F x (r t) b) atTop (𝓝 1))
    (hGn : Tendsto (fun t => liftedFrameNormalization G x (r t) b) atTop (𝓝 1)) :
    F = G :=
  actualEntireFrames_eq_of_lifted_limits_for_member 0 x hF hG hd hr hp hn hFp hGp hFn hGn

/-- Exact two-term radial phase on the original branch in one sector. -/
private lemma liftedSpectralPhase_square (x : ℂ) {t θ : ℝ} (ht : 0 < t)
    (hθ : |θ| < 2 * Real.pi / 5) :
    liftedSpectralPhase x (t ^ 2) θ =
      (4 / 5 : ℂ) * coneRootUnit θ ^ 5 * (t : ℂ) ^ 5 + (x * coneRootUnit θ) * (t : ℂ) := by
  have h : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_lt.mp hθ).1, Real.pi_pos], by linarith [(abs_lt.mp hθ).2, Real.pi_pos]⟩
  rw [liftedSpectralPhase_eq_infinityTheta x (sq_pos_of_pos ht) h,
    ← spectralConeRay_square, cone_square_theta x ht hθ, conePhase]
  push_cast
  field_simp [ofReal_ne_zero.mpr ht.ne']

private lemma tendsto_two_powers_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => a * t ^ 5 + b * t) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * |b| / a),
    (tendsto_atTop.1 (tendsto_id.const_mul_atTop (half_pos ha)) M)] with t ht htb hM
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hpow : t ^ 2 ≤ t ^ 5 := pow_le_pow_right₀ ht (by decide)
  have hab : |b| ≤ (a / 2) * t := by
    have h := (div_le_iff₀ ha).mp htb
    linarith
  have hbt : -(a / 2) * t ^ 5 ≤ b * t := by
    have hneg : -|b| ≤ b := by
      have h := le_abs_self (-b)
      rw [abs_neg] at h
      linarith
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg hab) ht₀
    have h2 := mul_le_mul_of_nonneg_left hpow (half_pos ha).le
    have h3 := mul_le_mul_of_nonneg_right hneg ht₀
    nlinarith only [h1, h2, h3]
  have hpow' : t ≤ t ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ 5 by decide)
  have h4 := mul_le_mul_of_nonneg_left hpow' (half_pos ha).le
  change M ≤ (a / 2) * t at hM
  nlinarith only [hM, h4, hbt]

private lemma liftedSpectralPhase_square_re (x : ℂ) {t θ : ℝ} (ht : 0 < t)
    (hθ : |θ| < 2 * Real.pi / 5) :
    (liftedSpectralPhase x (t ^ 2) θ).re =
      (4 / 5 * Real.cos (5 * θ / 2)) * t ^ 5 + (x * coneRootUnit θ).re * t := by
  have hreal : ((t : ℂ) ^ 5).re = t ^ 5 := by rw [← Complex.ofReal_pow, ofReal_re]
  have him : ((t : ℂ) ^ 5).im = 0 := by rw [← Complex.ofReal_pow, ofReal_im]
  rw [liftedSpectralPhase_square x ht hθ]
  simp [coneRootUnit_fifth, Complex.exp_re, Complex.mul_re, hreal, him]

private lemma liftedSpectralPhase_square_re_tendsto_pos (x : ℂ) {θ : ℝ}
    (hθ : |θ| < 2 * Real.pi / 5) (hc : 0 < Real.cos (5 * θ / 2)) :
    Tendsto (fun t => (liftedSpectralPhase x (t ^ 2) θ).re) atTop atTop := by
  apply (tendsto_two_powers_of_pos (x * coneRootUnit θ).re
    (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hc)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (liftedSpectralPhase_square_re x ht hθ).symm

private lemma liftedSpectralPhase_square_re_tendsto_neg (x : ℂ) {θ : ℝ}
    (hθ : |θ| < 2 * Real.pi / 5) (hc : Real.cos (5 * θ / 2) < 0) :
    Tendsto (fun t => -(liftedSpectralPhase x (t ^ 2) θ).re) atTop atTop := by
  have hp : 0 < -(4 / 5 * Real.cos (5 * θ / 2)) := by linarith
  apply (tendsto_two_powers_of_pos (-(x * coneRootUnit θ).re) hp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [liftedSpectralPhase_square_re x ht hθ]
  ring

/-- The upper principal spectral cone fixes an entire normalized frame of each original member. -/
theorem actualEntireFrames_eq_of_upper_principal_cone (k : ℤ) (x : ℂ) {F G : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA k z x * F z) z)
    (hG : ∀ z : ℂ, HasDerivAt G (actualLaxA k z x * G z) z)
    (hd : ∀ z : ℂ, Matrix.det (F z) = -1)
    (hLim : ∀ {φ : ℝ}, φ ∈ Ioo 0 (2 * Real.pi / 5) →
      Tendsto (fun r : ℝ => liftedFrameNormalization F x r φ) atTop (𝓝 1) ∧
      Tendsto (fun r : ℝ => liftedFrameNormalization G x r φ) atTop (𝓝 1)) :
    F = G := by
  let φ₁ : ℝ := Real.pi / 10
  let φ₂ : ℝ := 3 * Real.pi / 10
  have hφ₁ : φ₁ ∈ Ioo 0 (2 * Real.pi / 5) :=
    ⟨by dsimp [φ₁]; positivity, by dsimp [φ₁]; linarith [Real.pi_pos]⟩
  have hφ₂ : φ₂ ∈ Ioo 0 (2 * Real.pi / 5) :=
    ⟨by dsimp [φ₂]; positivity, by dsimp [φ₂]; linarith [Real.pi_pos]⟩
  have hc₁ : 0 < Real.cos (5 * φ₁ / 2) := by
    rw [show 5 * φ₁ / 2 = Real.pi / 4 by dsimp [φ₁]; ring, Real.cos_pi_div_four]
    positivity
  have hc₂ : Real.cos (5 * φ₂ / 2) < 0 := by
    rw [show 5 * φ₂ / 2 = Real.pi - Real.pi / 4 by dsimp [φ₂]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    exact neg_lt_zero.mpr (by positivity)
  have hpos := liftedSpectralPhase_square_re_tendsto_pos x
    (by rw [abs_of_pos hφ₁.1]; exact hφ₁.2) hc₁
  have hneg := liftedSpectralPhase_square_re_tendsto_neg x
    (by rw [abs_of_pos hφ₂.1]; exact hφ₂.2) hc₂
  have hr := (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => sq_pos_of_pos ht
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  exact actualEntireFrames_eq_of_lifted_limits_for_member k x hF hG hd hr hpos hneg
    ((hLim hφ₁).1.comp hsq) ((hLim hφ₁).2.comp hsq)
    ((hLim hφ₂).1.comp hsq) ((hLim hφ₂).2.comp hsq)

private lemma adjacent_angle_eq (j : ℤ) (φ : ℝ) :
    -(2 * Real.pi / 5 - φ) + kapaevSpectralAngle (-(j - 1)) =
      φ + kapaevSpectralAngle (-j) := by
  unfold kapaevSpectralAngle
  push_cast
  ring

private lemma shifted_upper_lower_limits (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
    let a := φ + kapaevSpectralAngle (-j)
    Tendsto (fun t : ℝ =>
      liftedFrameNormalization (actualCyclicUpperFrame j x) x (t ^ 2) a) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ =>
      liftedFrameNormalization (actualCyclicLowerFrame (j - 1) x) x (t ^ 2) a) atTop (𝓝 1) := by
  have hs : 2 * Real.pi / 5 - φ ∈ Ioo 0 (2 * Real.pi / 5) :=
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have h1 := (actualCyclicFrame_identity_limits j hx hφ).1.comp hp
  have h2 := (actualCyclicFrame_identity_limits (j - 1) hx hs).2.comp hp
  exact ⟨h1, by simpa only [Function.comp_def, adjacent_angle_eq] using h2⟩

/-- The exact interior lifted cone of the original indexed frame contains
two tails whose real phases have opposite signs. -/
theorem actualEntireFrames_eq_of_shifted_upper_sector (j : ℤ) (x : ℂ)
    {F G : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA 0 z x * F z) z)
    (hG : ∀ z : ℂ, HasDerivAt G (actualLaxA 0 z x * G z) z)
    (hd : ∀ z : ℂ, Matrix.det (F z) = -1)
    (hLim : ∀ {φ : ℝ}, φ ∈ Ioo 0 (2 * Real.pi / 5) →
      let a := φ + kapaevSpectralAngle (-j)
      Tendsto (fun t : ℝ => liftedFrameNormalization F x (t ^ 2) a) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => liftedFrameNormalization G x (t ^ 2) a) atTop (𝓝 1)) :
    F = G := by
  let φ₁ : ℝ := Real.pi / 10
  let φ₂ : ℝ := 3 * Real.pi / 10
  let a := φ₁ + kapaevSpectralAngle (-j)
  let b := φ₂ + kapaevSpectralAngle (-j)
  let xj := kapaevRotation (-j) * x
  have hφ₁ : φ₁ ∈ Ioo 0 (2 * Real.pi / 5) :=
    ⟨by dsimp [φ₁]; positivity, by dsimp [φ₁]; linarith [Real.pi_pos]⟩
  have hφ₂ : φ₂ ∈ Ioo 0 (2 * Real.pi / 5) :=
    ⟨by dsimp [φ₂]; positivity, by dsimp [φ₂]; linarith [Real.pi_pos]⟩
  obtain ⟨hpF, hpG⟩ := hLim hφ₁
  obtain ⟨hnF, hnG⟩ := hLim hφ₂
  have hc₁ : 0 < Real.cos (5 * φ₁ / 2) := by
    rw [show 5 * φ₁ / 2 = Real.pi / 4 by dsimp [φ₁]; ring, Real.cos_pi_div_four]
    positivity
  have hc₂ : Real.cos (5 * φ₂ / 2) < 0 := by
    rw [show 5 * φ₂ / 2 = Real.pi - Real.pi / 4 by dsimp [φ₂]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    exact neg_lt_zero.mpr (by positivity)
  have hpos := liftedSpectralPhase_square_re_tendsto_pos xj
    (by rw [abs_of_pos hφ₁.1]; exact hφ₁.2) hc₁
  have hneg := liftedSpectralPhase_square_re_tendsto_neg xj
    (by rw [abs_of_pos hφ₂.1]; exact hφ₂.2) hc₂
  have hA (t : ℝ) : liftedSpectralPhase x (t ^ 2) a =
      kapaevPhaseSign (-j) * liftedSpectralPhase xj (t ^ 2) φ₁ :=
    liftedSpectralPhase_add_rotation (-j) x (t ^ 2) φ₁
  have hB (t : ℝ) : liftedSpectralPhase x (t ^ 2) b =
      kapaevPhaseSign (-j) * liftedSpectralPhase xj (t ^ 2) φ₂ :=
    liftedSpectralPhase_add_rotation (-j) x (t ^ 2) φ₂
  have hr : ∀ᶠ t : ℝ in atTop, 0 < t ^ 2 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => sq_pos_of_pos ht
  rcases kapaevEigenvectorRotation_cases (-j) with ⟨hs, _⟩ | ⟨hs, _⟩
  · have hp' : Tendsto (fun t => (liftedSpectralPhase x (t ^ 2) a).re) atTop atTop := by
      simpa only [hA, hs, one_mul] using hpos
    have hn' : Tendsto (fun t => -(liftedSpectralPhase x (t ^ 2) b).re) atTop atTop := by
      simpa only [hB, hs, one_mul] using hneg
    exact actualEntireFrames_eq_of_lifted_limits x hF hG hd hr hp' hn' hpF hpG hnF hnG
  · have hp' : Tendsto (fun t => (liftedSpectralPhase x (t ^ 2) b).re) atTop atTop := by
      simpa only [hB, hs, neg_one_mul, neg_re] using hneg
    have hn' : Tendsto (fun t => -(liftedSpectralPhase x (t ^ 2) a).re) atTop atTop := by
      simpa only [hA, hs, neg_one_mul, neg_re, neg_neg] using hpos
    exact actualEntireFrames_eq_of_lifted_limits x hF hG hd hr hp' hn' hnF hnG hpF hpG

/-- The upper original normalized frame on one lifted ray and the lower
original normalized frame on the next lifted ray are the same entire solution. -/
theorem actualCyclicUpperFrame_eq_previousLower (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) :
    actualCyclicUpperFrame j x = actualCyclicLowerFrame (j - 1) x := by
  exact actualEntireFrames_eq_of_shifted_upper_sector j x
    (actualCyclicUpperFrame_hasDerivAt j hx)
    (actualCyclicLowerFrame_hasDerivAt (j - 1) hx)
    (fun z => (actualCyclicFrames_det j x z).1)
    (shifted_upper_lower_limits j hx)

end WP.Analysis.PainleveKapaevActual
