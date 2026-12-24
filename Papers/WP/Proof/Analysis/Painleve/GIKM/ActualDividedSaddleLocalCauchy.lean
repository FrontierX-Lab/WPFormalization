import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleBranches
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleHolomorphicSides
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.AnalyticContourJumpCancellation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Local Cauchy subtraction for the exact divided frame on the physical saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual PainleveCauchyActual
open scoped Topology Interval Matrix.Norms.Elementwise

private lemma measurable_cpow_constant (p : ℂ) : Measurable (fun z : ℂ => z ^ p) := by
  simp only [cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.measurable_exp.comp (Complex.measurable_log.mul_const p))

/-- The original holomorphic saddle coordinate is globally measurable. -/
theorem saddleContourHolomorphic_measurable (a : ℝ) :
    Measurable (saddleContourHolomorphic a) := by
  let D (z : ℂ) := (1 + (8 / 3 : ℂ) * z ^ 2 + (16 / 5 : ℂ) * z ^ 4) ^ (1 / 2 : ℂ)
  let P (z : ℂ) := (z ^ 2 + 1 / 2 + D z / 2) ^ (1 / 2 : ℂ)
  have hD : Measurable D := (measurable_cpow_constant _).comp (by fun_prop)
  have hP : Measurable P := (measurable_cpow_constant _).comp (by fun_prop)
  change Measurable (fun z : ℂ => 3 * (a : ℂ) * (P z - z * I) ^ 2 - 2 * a)
  fun_prop

private lemma saddle_chart_small_real_interval {q : ℝ} {d : ℝ} (hd : 0 < d)
    {s : ℝ} (hs : s ∈ [[q - d / 2, q + d / 2]]) : (s : ℂ) ∈ ball (q : ℂ) d := by
  rw [uIcc_of_le (by linarith only [hd] : q - d / 2 ≤ q + d / 2)] at hs
  rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith only [hs.1, hd], by linarith only [hs.2, hd]⟩

/-- At each nonjunction point, the exact original frame minus the oriented local Cauchy
integral of its actual additive jump has a common analytic germ on both physical sides. -/
theorem actualDividedSaddle_localCauchy_subtraction_germ {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    {q : ℝ} (hq : q ≠ 0) (i j : Fin 2) :
    let φ := saddleContourHolomorphic a
    let P := fun z => actualDividedSaddleBranch a x 0 z i j
    let Q := fun z => actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z i j
    ∃ b₁ b₂ : ℝ, b₁ < q ∧ q < b₂ ∧
      (∀ t ∈ [[b₁, b₂]], (t < 0 ↔ q < 0)) ∧
      ∃ E : ℂ → ℂ, AnalyticAt ℂ E (q : ℂ) ∧
        (∀ᶠ z in 𝓝 (q : ℂ), z.im ≠ 0 →
          actualKapaevDeformedCorrection a ρ x (φ z) i j -
            cauchyFactor⁻¹ * (∫ t in b₁..b₂,
              saddleContourDeriv a t * (P (saddleContour a t) - Q (saddleContour a t)) /
                (saddleContour a t - φ z)) = E z) := by
  classical
  let φ := saddleContourHolomorphic a
  let v := saddleContour a q
  let A (z : ℂ) := actualDividedSaddleBranch a x 0 z i j
  let B (z : ℂ) := actualDividedSaddleBranch a x (if q < 0 then -1 else 2) z i j
  let k := deriv φ (q : ℂ)
  have hV : φ (q : ℂ) = v := saddleContourHolomorphic_real a q
  have hk : k ≠ 0 := by
    dsimp [k, φ]
    rw [deriv_saddleContourHolomorphic]
    exact saddleContourDeriv_ne_zero h.positiveScale q
  have hφ : AnalyticAt ℂ φ (q : ℂ) := saddleContourHolomorphic_analyticAt a q
  have hφm : Measurable φ := saddleContourHolomorphic_measurable a
  have hS := saddleContour_shift_slit h.positiveScale q
  have hA : AnalyticAt ℂ A v :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx 0 hS) i) j
  have hB : AnalyticAt ℂ B v :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx _ hS) i) j
  obtain ⟨R, hR, hExt⟩ := eventually_nhds_iff_ball.mp (hA.sub hB).eventually_analyticAt
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let f := (ball v R).piecewise (fun z => A z - B z) (fun _ => 0)
  have hF : AnalyticOnNhd ℂ f (ball v R) := by
    intro z hz
    apply (hExt z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (piecewise_eq_of_mem (ball v R) (fun w => A w - B w) (fun _ => 0) hw).symm
  have hCont : ContinuousOn (fun z => A z - B z) (ball v R) :=
    fun z hz => (hExt z hz).continuousAt.continuousWithinAt
  have hfm : Measurable f := hCont.measurable_piecewise
    continuous_const.continuousOn measurableSet_ball
  obtain ⟨δ, hδ, hδA, hδCut⟩ := exists_ball_dslope_div_mem_slitPlane hφ hk
  have hSmall : ∀ᶠ z in 𝓝 (q : ℂ), z ∈ ball (q : ℂ) δ ∧ φ z ∈ ball v r := by
    have hv : ball v r ∈ 𝓝 (φ (q : ℂ)) := by rw [hV]; exact ball_mem_nhds _ hr
    have hqNear : ∀ᶠ z in 𝓝 (q : ℂ), z ∈ ball (q : ℂ) δ := ball_mem_nhds _ hδ
    exact hqNear.and (hφ.continuousAt.tendsto.eventually hv)
  obtain ⟨d₀, hd₀, hD₀⟩ := eventually_nhds_iff_ball.mp hSmall
  let d := min d₀ |q|
  have hd : 0 < d := lt_min hd₀ (abs_pos.mpr hq)
  have hD (w : ℂ) (hw : w ∈ ball (q : ℂ) d) := hD₀ w (ball_subset_ball (min_le_left _ _) hw)
  let b₁ := q - d / 2
  let b₂ := q + d / 2
  have hb₁ : b₁ < q := by dsimp [b₁]; linarith
  have hb₂ : q < b₂ := by dsimp [b₂]; linarith
  have hSign (s : ℝ) (hs : s ∈ [[b₁, b₂]]) : s < 0 ↔ q < 0 := by
    rw [uIcc_of_le (hb₁.trans hb₂).le] at hs
    have hBound : d ≤ |q| := min_le_right _ _
    rcases lt_or_gt_of_ne hq with hn | hp
    · rw [abs_of_neg hn] at hBound
      have hsn : s < 0 := by dsimp [b₂] at hs; linarith only [hs.2, hn, hBound]
      exact iff_of_true hsn hn
    · rw [abs_of_pos hp] at hBound
      have hsp : 0 < s := by dsimp [b₁] at hs; linarith only [hs.1, hp, hBound]
      exact iff_of_false hsp.not_gt hp.not_gt
  have hqδ := (hD _ (mem_ball_self hd)).1
  have hqv := (hD _ (mem_ball_self hd)).2
  have hArc (s : ℝ) (hs : s ∈ [[b₁, b₂]]) := hD _ (saddle_chart_small_real_interval hd hs)
  let C (ε : ℝ) (z : ℂ) := cauchyFactor⁻¹ * localCurvedAnalyticCauchy φ k b₁ b₂ ε f z
  have hC (ε : ℝ) (he : ε ≠ 0) : AnalyticAt ℂ (C ε) (q : ℂ) := by
    apply analyticAt_const.mul
    exact localCurvedAnalyticCauchy_analyticAt isOpen_ball hδA.differentiableOn hφm
      (fun s hs => (hArc s hs).1) hqδ he (by simpa using hb₁) (by simpa using hb₂)
      (hδCut _ (hArc b₁ left_mem_uIcc).1 _ hqδ)
      (hδCut _ (hArc b₂ right_mem_uIcc).1 _ hqδ)
      (fun s hs => (hArc s hs).2) hqv hrR hfm hF
  have hAJ : AnalyticAt ℂ (A ∘ φ) (q : ℂ) := hA.comp_of_eq hφ hV
  have hBJ : AnalyticAt ℂ (B ∘ φ) (q : ℂ) := hB.comp_of_eq hφ hV
  have hTrace : ∀ᶠ t in 𝓝 q,
      A (φ ((t : ℝ) : ℂ)) - B (φ (t : ℂ)) = C 1 (t : ℂ) - C (-1) (t : ℂ) := by
    have ht : ∀ᶠ t in 𝓝 q, b₁ < t ∧ t < b₂ := Ioo_mem_nhds hb₁ hb₂
    filter_upwards [ht] with t hT
    have hBall := (hArc t (uIcc_of_le (hb₁.trans hb₂).le ▸ ⟨hT.1.le, hT.2.le⟩)).2
    have hMem : φ (t : ℂ) ∈ ball v R := (mem_ball.mp hBall).trans hrR
    have hf := piecewise_eq_of_mem (ball v R) (fun z => A z - B z) (fun _ => 0) hMem
    have hFac : cauchyFactor ≠ 0 := by
      unfold cauchyFactor
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    change _ = cauchyFactor⁻¹ * _ - cauchyFactor⁻¹ * _
    rw [← mul_sub, localCurvedAnalyticCauchy_jump φ k hT.1 hT.2, ← cauchyFactor,
      ← mul_assoc, inv_mul_cancel₀ hFac, one_mul]
    exact hf.symm
  let T (z : ℂ) := cauchyFactor⁻¹ * (∫ t in b₁..b₂,
    saddleContourDeriv a t * (A (saddleContour a t) - B (saddleContour a t)) /
      (saddleContour a t - φ z))
  have hEq {w : ℂ} (hw : w ∈ ball (q : ℂ) d) {ε : ℝ} (hs : 0 < ε * w.im) :
      T w = C ε w := by
    have hW := hD w hw
    have hC' := localCurvedAnalyticCauchy_eq_integral isOpen_ball hδA.differentiableOn hφm
      (fun s ht => (hArc s ht).1) (hb₁.trans hb₂) hs
      (fun s ht => hδCut w hW.1 _ (hArc s ht).1)
      (fun s ht => (hArc s ht).2) hW.2 hrR hfm hF
    unfold T C
    rw [hC']
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have hV' : φ (t : ℂ) ∈ ball v R := (mem_ball.mp (hArc t ht).2).trans hrR
    have hf := piecewise_eq_of_mem (ball v R) (fun z => A z - B z) (fun _ => 0) hV'
    change _ = deriv φ (t : ℂ) * f (φ (t : ℂ)) / (φ (t : ℂ) - φ w)
    rw [show deriv φ (t : ℂ) = saddleContourDeriv a t from deriv_saddleContourHolomorphic a t,
      show f (φ (t : ℂ)) = A (φ (t : ℂ)) - B (φ (t : ℂ)) from hf,
      show φ (t : ℂ) = saddleContour a t from saddleContourHolomorphic_real a t]
  have hSaddle := eventually_actualDividedSaddleBranch_eq_sides h x hq
  have hEqV : φ (q : ℂ) = saddleContour a q := hV
  rw [← hEqV] at hSaddle
  have hSide := hφ.continuousAt.tendsto.eventually hSaddle
  have hPhys := eventually_saddleContourHolomorphic_sides h.positiveScale q
  let H (z : ℂ) := actualKapaevDeformedCorrection a ρ x (φ z) i j - T z
  refine ⟨b₁, b₂, hb₁, hb₂, hSign, ?_⟩
  change ∃ E : ℂ → ℂ, AnalyticAt ℂ E (q : ℂ) ∧
    (∀ᶠ z in 𝓝 (q : ℂ), z.im ≠ 0 → H z = E z)
  apply analytic_contour_subtraction_germ hAJ hBJ (hC 1 one_ne_zero) (hC (-1) (by norm_num)) hTrace
  filter_upwards [hSide, hPhys, ball_mem_nhds (q : ℂ) hd] with w hw hwp hwd
  constructor
  · intro hi
    change H w = A (φ w) - C 1 w
    unfold H A
    rw [hw.1 (hwp.1 hi), hEq hwd (by simpa using hi : 0 < 1 * w.im)]
  · intro hi
    change H w = B (φ w) - C (-1) w
    unfold H B
    rw [hw.2 (hwp.2 hi), hEq hwd (by simpa using hi : 0 < (-1) * w.im)]

end WP.Analysis.PainleveKapaevSaddleActual
