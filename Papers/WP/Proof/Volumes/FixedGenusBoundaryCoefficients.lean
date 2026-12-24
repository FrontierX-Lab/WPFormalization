import Papers.WP.Proof.Volumes.FixedGenusPrincipalPole
import Papers.WP.Proof.Volumes.FixedGenusPoleRemainder
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Coefficient comparison at the physical fixed-genus critical point. -/

noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis WP.BoundaryConvolution

private def cuspGenerating (P : PsiTheory) (g p : ℕ) : ℂ → ℂ := iteratedDeriv p (Phi P g)

private lemma cuspGenerating_analytic (P : PsiTheory) (g p : ℕ) (z : ℂ)
    (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (cuspGenerating P g p) z := by
  simpa only [cuspGenerating, iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P g z hz).iterated_deriv p

private lemma realCoeff_sub_real_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (c : ℝ) (n : ℕ) :
    realCoeff (fun z => f z - (c : ℂ) * g z) n =
      realCoeff f n - c * realCoeff g n := by
  have h := taylor_sub hf (analyticAt_const.mul hg : AnalyticAt ℂ (fun z => (c : ℂ) * g z) 0)
  have he : (fun z => (c : ℂ) * g z) = (fun _ : ℂ => (c : ℂ)) * g := rfl
  have h' := congrArg (fun s : PowerSeries ℂ => (PowerSeries.coeff n s).re) h
  rw [← he] at h'
  have hh : realCoeff (fun z => f z - (c : ℂ) * g z) n =
      realCoeff f n - realCoeff (fun z => (c : ℂ) * g z) n := by
    simpa only [taylor_coeff, map_sub, Complex.sub_re, realCoeff] using h'
  rw [hh, realCoeff_const_mul]

private lemma criticalQuotient_bounded_away (P : PsiTheory) (N : ℂ → ℂ) (k : ℕ)
    (hN : Continuous N) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ →
      ‖N (PositiveConvolution.planarInverse P z) /
        (deriv X (PositiveConvolution.planarInverse P z)) ^ k‖ ≤ C := by
  let S : Set ℂ := Metric.closedBall 0 xCritical ∩ {z | η ≤ ‖z - (xCritical : ℂ)‖}
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) xCritical).inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  have hY : ContinuousOn (PositiveConvolution.closedPlanarInverse P) S :=
    (PositiveConvolution.closedPlanarInverse_continuousOn P).mono inter_subset_left
  have hD : ContinuousOn (fun z => deriv X (PositiveConvolution.closedPlanarInverse P z)) S :=
    X_differentiable.deriv.continuous.comp_continuousOn hY
  have hd (z : ℂ) (hz : z ∈ S) : deriv X (PositiveConvolution.closedPlanarInverse P z) ≠ 0 := by
    apply derivX_ne_zero_of_norm_lt
    apply PositiveConvolution.closedPlanarInverse_norm_lt P z (by simpa using hz.1)
    intro he
    have hh := hz.2
    change η ≤ ‖z - (xCritical : ℂ)‖ at hh
    rw [he, sub_self, norm_zero] at hh
    linarith
  let F : ℂ → ℂ := fun z => N (PositiveConvolution.closedPlanarInverse P z) /
    (deriv X (PositiveConvolution.closedPlanarInverse P z)) ^ k
  have hF : ContinuousOn F S := (hN.comp_continuousOn hY).div (hD.pow k)
    (fun z hz => pow_ne_zero _ (hd z hz))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz hdist => ?_⟩
  have hzS : z ∈ S := ⟨by simpa using hz.le, hdist⟩
  have he := hC z hzS
  dsimp [F] at he
  rw [PositiveConvolution.closedPlanarInverse_eq_inside P z hz] at he
  exact he.trans (le_max_right _ _)

private lemma cuspGenerating_eq_quotient (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    cuspGenerating P g p z = numerator P g p (PositiveConvolution.planarInverse P z) /
      (deriv X (PositiveConvolution.planarInverse P z)) ^ (complexity g p + dimension g p) := by
  apply (eq_div_iff (pow_ne_zero _ (PositiveConvolution.derivX_planarInverse_ne_zero P z hz))).mpr
  rw [numerator_Phi_complex P g p hs z hz, mul_comm]
  rfl

private lemma boundaryGenerating_eq_quotient (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (L : Fin p → ℝ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    boundaryG P g p L z = boundaryNumerator P g p L (PositiveConvolution.planarInverse P z) /
      (deriv X (PositiveConvolution.planarInverse P z)) ^ (complexity g p + dimension g p) := by
  apply (eq_div_iff (pow_ne_zero _ (PositiveConvolution.derivX_planarInverse_ne_zero P z hz))).mpr
  rw [boundaryNumerator_disk P g p hp hs L z hz, mul_comm]

private lemma principalPole_bounded_away (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ →
      ‖principalPole k z‖ ≤ C := by
  let S : Set ℂ := Metric.closedBall 0 xCritical ∩ {z | η ≤ ‖z - (xCritical : ℂ)‖}
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) xCritical).inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  have hT : ContinuousOn criticalRootParameter S :=
    criticalRootParameter_continuousOn_closed.mono inter_subset_left
  have hN (z : ℂ) (hz : z ∈ S) : criticalRootParameter z ≠ 0 := by
    apply criticalRootParameter_ne_zero_of_ne
    intro he
    have hh := hz.2
    change η ≤ ‖z - (xCritical : ℂ)‖ at hh
    rw [he, sub_self, norm_zero] at hh
    linarith
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn ((hT.inv₀ hN).pow k)
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz hdist => (hC z ⟨by simpa using hz.le, hdist⟩).trans (le_max_right _ _)⟩

private lemma cuspGen_principal_data (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hs : Stable g p) :
    let k := complexity g p + dimension g p
    let c := criticalCoefficient P g p / d.c ^ k
    let f : ℂ → ℂ := fun z => cuspGenerating P g p z - (c : ℂ) * principalPole k z
    AnalyticOnNhd ℂ f (Metric.ball 0 xCritical) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = criticalAmplitude d P g p (criticalRootParameter z) - (c : ℂ)) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C) := by
  dsimp only
  let k := complexity g p + dimension g p
  let c := criticalCoefficient P g p / d.c ^ k
  let f : ℂ → ℂ := fun z => cuspGenerating P g p z - (c : ℂ) * principalPole k z
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical) := by
    intro z hz
    exact (cuspGenerating_analytic P g p z (by simpa using hz)).sub
      (analyticAt_const.mul (principalPole_analytic k z (by simpa using hz)))
  have hloc : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = criticalAmplitude d P g p (criticalRootParameter z) - (c : ℂ) := by
    obtain ⟨η, hη, hh⟩ := marked_complex_puiseux d P g p hs
    refine ⟨η, hη, fun z hz hzη => ?_⟩
    have h := hh z hz hzη
    change criticalRootParameter z ^ k * cuspGenerating P g p z = _ at h
    dsimp [f]
    rw [mul_sub, h]
    unfold principalPole
    rw [inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (criticalRootParameter_ne_zero z hz)), mul_one]
  have hout (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C := by
    obtain ⟨C, hC, hCout⟩ := criticalQuotient_bounded_away P (numerator P g p) k
      (continuous_iff_continuousAt.mpr fun z => (numerator_analytic P g p z).continuousAt) η hη
    obtain ⟨D, hD, hDout⟩ := principalPole_bounded_away k η hη
    refine ⟨C + ‖(c : ℂ)‖ * D, add_pos_of_pos_of_nonneg hC (by positivity), fun z hz hdist => ?_⟩
    apply (norm_sub_le _ _).trans
    rw [norm_mul, cuspGenerating_eq_quotient P g p hs z hz]
    exact add_le_add (hCout z hz hdist)
      (mul_le_mul_of_nonneg_left (hDout z hz hdist) (norm_nonneg _))
  exact ⟨hf, hloc, hout⟩

private lemma cuspGen_principal_error (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hs : Stable g p) (hk : 3 ≤ complexity g p + dimension g p) :
    let k := complexity g p + dimension g p
    let c := criticalCoefficient P g p / d.c ^ k
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff (cuspGenerating P g p) n - c * realCoeff (principalPole k) n| *
        xCritical ^ n ≤ D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 3 / 4) := by
  dsimp only
  let k := complexity g p + dimension g p
  let c := criticalCoefficient P g p / d.c ^ k
  let f : ℂ → ℂ := fun z => cuspGenerating P g p z - (c : ℂ) * principalPole k z
  have h0 : criticalAmplitude d P g p 0 = (c : ℂ) := criticalAmplitude_zero d P g p
  obtain ⟨hf, hloc, hout⟩ := cuspGen_principal_data d P g p hs
  obtain ⟨D, hD, hbound⟩ := vanishing_critical_amplitude_coefficients f
    (fun t => criticalAmplitude d P g p t - (c : ℂ)) k hk
    ((criticalAmplitude_analytic d P g p).sub analyticAt_const) (by rw [h0, sub_self]) hf hloc hout
  refine ⟨D, hD, fun n => ?_⟩
  rw [← realCoeff_sub_real_mul
    (cuspGenerating_analytic P g p 0 (by simpa using critical_x_pos))
    (principalPole_analytic k 0 (by simpa using critical_x_pos))]
  exact hbound n

theorem cusp_marked_principal_sharp_error (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hs : Stable g p) (hk : 4 ≤ complexity g p + dimension g p) :
    let k := complexity g p + dimension g p
    let c := criticalCoefficient P g p / d.c ^ k
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff (iteratedDeriv p (Phi P g)) n - c * realCoeff (principalPole k) n| *
        xCritical ^ n ≤ D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 1) := by
  dsimp only
  let k := complexity g p + dimension g p
  let c := criticalCoefficient P g p / d.c ^ k
  let f : ℂ → ℂ := fun z => cuspGenerating P g p z - (c : ℂ) * principalPole k z
  have h0 : criticalAmplitude d P g p 0 = (c : ℂ) := criticalAmplitude_zero d P g p
  obtain ⟨hf, hloc, hout⟩ := cuspGen_principal_data d P g p hs
  obtain ⟨D, hD, hbound⟩ := vanishing_critical_amplitude_coefficients_sharp f
    (fun t => criticalAmplitude d P g p t - (c : ℂ)) k hk
    ((criticalAmplitude_analytic d P g p).sub analyticAt_const) (by rw [h0, sub_self]) hf hloc hout
  refine ⟨D, hD, fun n => ?_⟩
  change |realCoeff (cuspGenerating P g p) n - c * realCoeff (principalPole k) n| * xCritical ^ n ≤ _
  rw [← realCoeff_sub_real_mul
    (cuspGenerating_analytic P g p 0 (by simpa using critical_x_pos))
    (principalPole_analytic k 0 (by simpa using critical_x_pos))]
  exact hbound n

private lemma boundaryGen_difference_error (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p) (hk : 3 ≤ complexity g p + dimension g p)
    (L : Fin p → ℝ) :
    let k := complexity g p + dimension g p
    let c := ∏ i, boundaryFactor y₀ (L i)
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff (boundaryG P g p L) n - c * realCoeff (cuspGenerating P g p) n| *
        xCritical ^ n ≤ D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 3 / 4) := by
  dsimp only
  let k := complexity g p + dimension g p
  let c := ∏ i, boundaryFactor y₀ (L i)
  let f : ℂ → ℂ := fun z => boundaryG P g p L z - (c : ℂ) * cuspGenerating P g p z
  let A : ℂ → ℂ := fun t => boundaryCriticalAmplitude d P g p L t - (c : ℂ) * criticalAmplitude d P g p t
  have h0 : A 0 = 0 := by
    dsimp [A]
    rw [boundaryCriticalAmplitude_zero]
    ring
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical) := by
    intro z hz
    exact (boundaryG_analyticAt P g p L z (by simpa using hz)).sub
      (analyticAt_const.mul (cuspGenerating_analytic P g p z (by simpa using hz)))
  have hA : AnalyticAt ℂ A 0 :=
    (boundaryCriticalAmplitude_analytic d P g p L).sub
      (analyticAt_const.mul (criticalAmplitude_analytic d P g p))
  have hloc : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical → ‖z - (xCritical : ℂ)‖ < η →
      criticalRootParameter z ^ k * f z = A (criticalRootParameter z) := by
    obtain ⟨η₁, hη₁, h₁⟩ := marked_complex_puiseux d P g p hs
    obtain ⟨η₂, hη₂, h₂⟩ := boundary_complex_puiseux d P g p hp hs L
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun z hz hnear => ?_⟩
    have h₁' := h₁ z hz (hnear.trans_le (min_le_left _ _))
    have h₂' := h₂ z hz (hnear.trans_le (min_le_right _ _))
    change criticalRootParameter z ^ k * cuspGenerating P g p z = _ at h₁'
    change criticalRootParameter z ^ k * boundaryG P g p L z = _ at h₂'
    dsimp [f, A]
    rw [mul_sub, h₂', mul_left_comm, h₁']
  have hout (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, ‖z‖ < xCritical → η ≤ ‖z - (xCritical : ℂ)‖ → ‖f z‖ ≤ C := by
    obtain ⟨C, hC, hCout⟩ := criticalQuotient_bounded_away P (boundaryNumerator P g p L) k
      (continuous_iff_continuousAt.mpr fun z => (boundaryNumerator_analytic P g p L z).continuousAt) η hη
    obtain ⟨D, hD, hDout⟩ := criticalQuotient_bounded_away P (numerator P g p) k
      (continuous_iff_continuousAt.mpr fun z => (numerator_analytic P g p z).continuousAt) η hη
    refine ⟨C + ‖(c : ℂ)‖ * D, add_pos_of_pos_of_nonneg hC (by positivity), fun z hz hdist => ?_⟩
    apply (norm_sub_le _ _).trans
    rw [norm_mul, boundaryGenerating_eq_quotient P g p hp hs L z hz,
      cuspGenerating_eq_quotient P g p hs z hz]
    exact add_le_add (hCout z hz hdist)
      (mul_le_mul_of_nonneg_left (hDout z hz hdist) (norm_nonneg _))
  obtain ⟨D, hD, hbound⟩ := vanishing_critical_amplitude_coefficients f A k hk hA h0 hf hloc hout
  refine ⟨D, hD, fun n => ?_⟩
  rw [← realCoeff_sub_real_mul
    (boundaryG_analyticAt P g p L 0 (by simpa using critical_x_pos))
    (cuspGenerating_analytic P g p 0 (by simpa using critical_x_pos))]
  exact hbound n

private lemma critical_exponents_split (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 3 / 4) =
      ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) + 2) ^ (-1 / 4 : ℝ) := by
  rw [← Real.rpow_add (by positivity), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  congr 1
  ring

private lemma inverse_quarter_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  simpa only [neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp ht

private lemma cuspGen_coeff_lower (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) (hk : 3 ≤ complexity g p + dimension g p) :
    let k := complexity g p + dimension g p
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      b * ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1) ≤
        realCoeff (cuspGenerating P g p) n * xCritical ^ n := by
  obtain ⟨d⟩ := exists_criticalFoldData
  dsimp only
  let k := complexity g p + dimension g p
  let c := criticalCoefficient P g p / d.c ^ k
  have hc : 0 < c := div_pos (criticalCoefficient_pos P g p hs) (pow_pos d.c_pos _)
  obtain ⟨a, ha, hlead⟩ := principalPole_coeff_lower k (by omega)
  obtain ⟨D, hD, herr⟩ := cuspGen_principal_error d P g p hs hk
  refine ⟨c * a / 2, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => D * ((n : ℝ) + 2) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using inverse_quarter_tendsto.const_mul D
  filter_upwards [hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < c * a / 2 by positivity))]
    with n hsmall
  let W := ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1)
  have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have he := herr n
  change |realCoeff (cuspGenerating P g p) n - c * realCoeff (principalPole k) n| *
    xCritical ^ n ≤ D * ((n : ℝ) + 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 3 / 4) at he
  rw [critical_exponents_split k hk n] at he
  have hlo := mul_le_mul_of_nonneg_right (neg_abs_le (realCoeff (cuspGenerating P g p) n -
    c * realCoeff (principalPole k) n)) (pow_nonneg critical_x_pos.le n)
  have hbig := mul_le_mul_of_nonneg_left (hlead n) hc.le
  have hsmall' := mul_le_mul_of_nonneg_right hsmall.le hW
  change D * ((n : ℝ) + 2) ^ (-1 / 4 : ℝ) * W ≤ c * a / 2 * W at hsmall'
  change c * a / 2 * W ≤ _
  change c * (a * W) ≤ _ at hbig
  nlinarith only [he, hlo, hbig, hsmall']

/-- Pointwise coefficient ratio on the original generating functions. The
fixed case with few labels is handled downstream by adding zero labels. -/
theorem boundary_cusp_coefficient_ratio_tendsto (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (hk : 3 ≤ complexity g p + dimension g p) (L : Fin p → ℝ) :
    Tendsto (fun n : ℕ => realCoeff (boundaryG P g p L) n /
      realCoeff (cuspGenerating P g p) n) atTop (𝓝 (∏ i, boundaryFactor y₀ (L i))) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  let k := complexity g p + dimension g p
  let c := ∏ i, boundaryFactor y₀ (L i)
  obtain ⟨D, hD, hDbd⟩ := boundaryGen_difference_error d P g p hp hs hk L
  obtain ⟨b, hb, hlower⟩ := cuspGen_coeff_lower P g p hs hk
  have hlim : Tendsto (fun n : ℕ => (D / b) * ((n : ℝ) + 2) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using inverse_quarter_tendsto.const_mul (D / b)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlower.and (hlim.eventually (eventually_lt_nhds hε)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hl, hsmall⟩ := hN _ hn
  let α := realCoeff (boundaryG P g p L) n
  let γ := realCoeff (cuspGenerating P g p) n
  let W := ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1)
  let e := ((n : ℝ) + 2) ^ (-1 / 4 : ℝ)
  change b * W ≤ γ * xCritical ^ n at hl
  have hW : 0 < W := Real.rpow_pos_of_pos (by positivity) _
  have hγx : 0 < γ * xCritical ^ n := (mul_pos hb hW).trans_le hl
  have hx : 0 < xCritical ^ n := pow_pos critical_x_pos _
  have hγ : 0 < γ := pos_of_mul_pos_left hγx hx.le
  have he := hDbd n
  rw [critical_exponents_split k hk n] at he
  change |α - c * γ| * xCritical ^ n ≤ D * (W * e) at he
  change D / b * e < ε at hsmall
  change dist (α / γ) c < ε
  rw [Real.dist_eq]
  have hquot : α / γ - c = (α - c * γ) / γ := by field_simp [hγ.ne']
  rw [hquot, abs_div, abs_of_pos hγ]
  apply (div_lt_iff₀ hγ).mpr
  apply (lt_of_mul_lt_mul_right _ hx.le)
  have hε' := mul_lt_mul_of_pos_right hsmall (mul_pos hb hW)
  have hε'' := mul_le_mul_of_nonneg_left hl hε.le
  field_simp [hb.ne'] at hε'
  have hεW := mul_lt_mul_of_pos_right hε' hW
  nlinarith only [he, hεW, hε'']

/-- The fixed-genus marked cusp coefficient and its principal pole have
the same normalized leading term, for a stable sufficiently marked type. -/
theorem cusp_marked_principal_normalized_limit (d : CriticalFoldData) (P : PsiTheory)
    (g p : ℕ) (hs : Stable g p) (hk : 3 ≤ complexity g p + dimension g p) :
    let k := complexity g p + dimension g p
    let c := criticalCoefficient P g p / d.c ^ k
    Tendsto (fun n : ℕ => (realCoeff (iteratedDeriv p (Phi P g)) n -
      c * realCoeff (principalPole k) n) * xCritical ^ n /
        ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1)) atTop (𝓝 0) := by
  dsimp only
  let k := complexity g p + dimension g p
  let c := criticalCoefficient P g p / d.c ^ k
  obtain ⟨D, hD, hbound⟩ := cuspGen_principal_error d P g p hs hk
  have hlim : Tendsto (fun n : ℕ => D * ((n : ℝ) + 2) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using inverse_quarter_tendsto.const_mul D
  apply squeeze_zero_norm' _ hlim
  apply Eventually.of_forall
  intro n
  let W := ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1)
  have hW : 0 < W := Real.rpow_pos_of_pos (by positivity) _
  change ‖(realCoeff (cuspGenerating P g p) n -
    c * realCoeff (principalPole k) n) * xCritical ^ n / W‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hW,
    abs_of_pos (pow_pos critical_x_pos _)]
  apply (div_le_iff₀ hW).mpr
  have h := hbound n
  rw [critical_exponents_split k hk n] at h
  exact h.trans_eq (by dsimp [W]; ring)

end WP.FixedGenus
