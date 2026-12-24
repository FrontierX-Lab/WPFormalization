import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCanonicalHorizontalJet

/-! Actual initial jets and the exact profile-error equation. No uniform
logarithmic-window tracking or pole-entry existence is assumed or asserted. -/
noncomputable section
namespace WP.Analysis.PainleveActualEntry
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open PainleveBorel PainleveActualTwoSector PainleveCCHActual
open PainleveOrderedJumpActual PainleveSectorStable PainleveNativeActual
open scoped Topology

lemma entry_negative_point_slit {t : ℝ} (ht : 0 < t) : -(t : ℂ) * I ∈ slitPlane := by
  right
  simpa using ht.ne'

lemma entryGauge_negative_norm {t : ℝ} (ht : 0 < t) :
    ‖nativeGauge (-(t : ℂ) * I)‖ = 1 / Real.sqrt t := by
  unfold nativeGauge
  rw [norm_div, Complex.norm_exp, complex_norm_sqrt]
  simp [abs_of_pos ht]

lemma actualEntryAmplitude_reconstruct {z : ℂ} (hz : z ≠ 0) :
    actualNativeSolution .upper z - actualNativeSolution .lower z =
      nativeGauge z * actualEntryAmplitude z := by
  have he := nativeGauge_amplitude hz
  unfold actualEntryAmplitude
  calc
    _ = (sqrt z * exp z * nativeGauge z) *
        (actualNativeSolution .upper z - actualNativeSolution .lower z) := by rw [he, one_mul]
    _ = _ := by ring

lemma actualEntryAmplitude_reconstruct_deriv {z : ℂ} (hz : z ∈ slitPlane)
    (hu : AnalyticAt ℂ (actualNativeSolution .upper) z)
    (hl : AnalyticAt ℂ (actualNativeSolution .lower) z) :
    deriv (actualNativeSolution .upper) z - deriv (actualNativeSolution .lower) z =
      nativeGauge z * (nativeLogDerivative z * actualEntryAmplitude z +
        deriv actualEntryAmplitude z) := by
  have hα : AnalyticAt ℂ actualEntryAmplitude z :=
    ((Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hz).mul
      analyticAt_id.cexp).mul (hu.sub hl)
  have he : (fun w => actualNativeSolution .upper w - actualNativeSolution .lower w)
      =ᶠ[𝓝 z] fun w => nativeGauge w * actualEntryAmplitude w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact actualEntryAmplitude_reconstruct (slitPlane_ne_zero hw)
  have hd0 := (nativeGauge_hasDerivAt hz).mul hα.differentiableAt.hasDerivAt
  have hd := hd0.congr_of_eventuallyEq he
  have hh := (hu.differentiableAt.hasDerivAt.sub hl.differentiableAt.hasDerivAt).unique hd
  linear_combination hh

/-- Both actual ordinary initial jets have inverse-t errors around the
fixed signed gauge mode. Constants are common to all sufficiently large t. -/
theorem actual_negative_initial_linear_jet :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      AnalyticAt ℂ (actualNativeSolution .upper) (-(t : ℂ) * I) ∧
      ‖actualNativeSolution .upper (-(t : ℂ) * I) -
        nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ ≤ C / t ∧
      ‖deriv (actualNativeSolution .upper) (-(t : ℂ) * I) +
        nativeStokesMultiplier * nativeGauge (-(t : ℂ) * I)‖ ≤ C / t := by
  obtain ⟨C, S, hC, hS, hb⟩ := actual_negative_ray_amplitude_jet
  obtain ⟨K, V, hK, hV, hk⟩ := actual_lower_negative_ray_ordinary_jet
  obtain ⟨U, _, hu⟩ := actual_upper_negative_imaginary_regular
  obtain ⟨H, _, hl⟩ := (actualNativeSolution_nativeSmall .lower).analytic (Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  let T := max (max S V) (max U H) + 2
  let B := K + 3 * C + ‖nativeStokesMultiplier‖ + 1
  refine ⟨B, T, by dsimp [B]; positivity, ?_, ?_⟩
  · have := (le_max_left S V).trans (le_max_left (max S V) (max U H))
    dsimp [T]; linarith
  intro t ht
  have htS : S ≤ t := by
    have := (le_max_left S V).trans (le_max_left (max S V) (max U H)); dsimp [T] at ht; linarith
  have htV : V ≤ t := by
    have := (le_max_right S V).trans (le_max_left (max S V) (max U H)); dsimp [T] at ht; linarith
  have htU : U < t := by
    have := (le_max_left U H).trans (le_max_right (max S V) (max U H)); dsimp [T] at ht; linarith
  have htH : H < t := by
    have := (le_max_right U H).trans (le_max_right (max S V) (max U H)); dsimp [T] at ht; linarith
  have ht1 : 1 ≤ t := hS.le.trans htS
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
  let z := -(t : ℂ) * I
  have hzn : ‖z‖ = t := by simp [z, abs_of_pos ht0]
  have hau := (hu t htU).1
  have hal := hl _ (PainleveCCHActual.selected_mem_nativeDomain .lower htH)
  rw [ray_negative_imaginary] at hal
  have hslt := entry_negative_point_slit ht0
  have hα := hb t htS
  have h0 := hk t htV
  have hgv : ‖nativeGauge z‖ = 1 / Real.sqrt t := entryGauge_negative_norm ht0
  have hL : ‖nativeLogDerivative z‖ ≤ 2 := by
    unfold nativeLogDerivative
    apply (norm_sub_le _ _).trans
    simp only [norm_neg, norm_one, norm_div, norm_mul, Complex.norm_ofNat, hzn]
    apply add_le_of_le_sub_left
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    nlinarith
  have hLp : ‖nativeLogDerivative z + 1‖ = 1 / (2 * t) := by
    unfold nativeLogDerivative
    have he : (-1 - 1 / (2 * z) : ℂ) + 1 = -(1 / (2 * z)) := by ring
    rw [he, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, hzn]
  have hkv : K / t ^ 2 ≤ K / t := by gcongr; nlinarith
  have hrec := actualEntryAmplitude_reconstruct (slitPlane_ne_zero hslt)
  have hrd := actualEntryAmplitude_reconstruct_deriv hslt hau hal
  have hv : ‖actualNativeSolution .upper z - nativeStokesMultiplier * nativeGauge z‖ ≤
      (K + C) / t := by
    have he : actualNativeSolution .upper z - nativeStokesMultiplier * nativeGauge z =
        actualNativeSolution .lower z +
          nativeGauge z * (actualEntryAmplitude z - nativeStokesMultiplier) := by
      linear_combination hrec
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hgv]
    calc
      _ ≤ K / t + (1 / Real.sqrt t) * (C / Real.sqrt t) := by
        gcongr
        · exact h0.1.trans hkv
        · exact hα.2.1
      _ = _ := by
        field_simp
        nlinarith [Real.sq_sqrt ht0.le]
  have hd : ‖deriv (actualNativeSolution .upper) z +
      nativeStokesMultiplier * nativeGauge z‖ ≤
      (K + 3 * C + ‖nativeStokesMultiplier‖) / t := by
    have he : deriv (actualNativeSolution .upper) z +
        nativeStokesMultiplier * nativeGauge z =
        deriv (actualNativeSolution .lower) z + nativeGauge z *
          (nativeLogDerivative z * (actualEntryAmplitude z - nativeStokesMultiplier) +
            deriv actualEntryAmplitude z +
              (nativeLogDerivative z + 1) * nativeStokesMultiplier) := by
      linear_combination hrd
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hgv]
    have hinner :
        ‖nativeLogDerivative z * (actualEntryAmplitude z - nativeStokesMultiplier) +
          deriv actualEntryAmplitude z +
            (nativeLogDerivative z + 1) * nativeStokesMultiplier‖ ≤
          3 * C / Real.sqrt t + ‖nativeStokesMultiplier‖ / (2 * t) := by
      apply ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) le_rfl)) (norm_mul_le _ _))).trans
      rw [hLp]
      calc
        _ ≤ 2 * (C / Real.sqrt t) + C / Real.sqrt t +
            (1 / (2 * t)) * ‖nativeStokesMultiplier‖ := by
          gcongr
          · exact hα.2.1
          · exact hα.2.2
        _ = _ := by ring
    calc
      _ ≤ K / t + (1 / Real.sqrt t) *
          (3 * C / Real.sqrt t + ‖nativeStokesMultiplier‖ / (2 * t)) := by
        gcongr
        exact h0.2.trans hkv
      _ ≤ _ := by
        field_simp
        rw [Real.sq_sqrt ht0.le]
        have hst : Real.sqrt t ≤ 2 * t := by nlinarith [Real.sq_sqrt ht0.le]
        nlinarith [mul_nonneg (norm_nonneg nativeStokesMultiplier) (sub_nonneg.mpr hst)]
  refine ⟨hau, hv.trans ?_, hd.trans ?_⟩
  · exact div_le_div_of_nonneg_right
      (by dsimp [B]; nlinarith [norm_nonneg nativeStokesMultiplier]) ht0.le
  · exact div_le_div_of_nonneg_right (by dsimp [B]; linarith) ht0.le

def actualEntranceError (z : ℂ) : ℂ := actualNativeSolution .upper z - entranceModel z

lemma entranceModel_analyticAt {z : ℂ} (hz : z ∈ slitPlane)
    (hξ : entrancePhase z ≠ 12) : AnalyticAt ℂ entranceModel z := by
  have hp : AnalyticAt ℂ entrancePhase z := analyticAt_const.mul (nativeGauge_analytic z hz)
  exact ((analyticAt_const.mul hp).div ((hp.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr hξ)))

/-- Exact error equation at each actual ordinary point. This is not a
uniform-window regularity or tracking assumption for the actual solution. -/
theorem actualEntranceError_equation {z : ℂ}
    (hz : z / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (hs : z ∈ slitPlane) (hξ : entrancePhase z ≠ 12)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) z) :
    deriv (deriv actualEntranceError) z + deriv actualEntranceError z / z -
      actualEntranceError z - entranceModel z * actualEntranceError z -
        actualEntranceError z ^ 2 / 2 = -nativeResidual entranceModel z := by
  have hm := entranceModel_analyticAt hs hξ
  have he : deriv actualEntranceError =ᶠ[𝓝 z] fun w =>
      deriv (actualNativeSolution .upper) w - deriv entranceModel w := by
    filter_upwards [ha.eventually_analyticAt, hm.eventually_analyticAt] with w hw hmw
    exact deriv_sub hw.differentiableAt hmw.differentiableAt
  have h1 : deriv actualEntranceError z =
      deriv (actualNativeSolution .upper) z - deriv entranceModel z :=
    he.eq_of_nhds
  have hdd : deriv (fun w => deriv (actualNativeSolution .upper) w - deriv entranceModel w) z =
      deriv (deriv (actualNativeSolution .upper)) z - deriv (deriv entranceModel) z :=
    deriv_sub ha.deriv.differentiableAt hm.deriv.differentiableAt
  have h2 := he.deriv_eq.trans hdd
  rw [h1, h2]
  have ho := actualNativeSolution_ode .upper z hz ha
  unfold actualEntranceError nativeResidual
  linear_combination ho

end WP.Analysis.PainleveActualEntry
