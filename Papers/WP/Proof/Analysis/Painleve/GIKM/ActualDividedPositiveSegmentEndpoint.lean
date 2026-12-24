import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveSegmentCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalStraightCauchyEndpoint

/-! Junction control for the full finite positive component of the original contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Metric Set PainleveKapaevActual
open scoped Topology

/-- At each of its two original endpoints, the full positive Cauchy integral
grows slower than a simple pole on the complement of the real line. -/
theorem tendsto_mul_actualDividedPositiveSegmentCauchy_at_endpoint {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hq : q = a * ρ - 2 * a ∨ q = a) (i j : Fin 2) :
    Tendsto (fun z : ℂ => (z - (q : ℂ)) * actualDividedPositiveSegmentCauchy a ρ x i j z)
      (𝓝[{z : ℂ | z.im ≠ 0}] (q : ℂ)) (𝓝 0) := by
  classical
  let l := a * ρ - 2 * a
  let c := ((l + a) / 2 : ℝ)
  let r := (a - l) / 2 + a * ρ / 4
  let R := (a - l) / 2 + a * ρ / 2
  let F (z : ℂ) := actualDividedSaddleBranch a x (-1) z i j -
    actualDividedSaddleBranch a x 2 z i j
  let f := (ball (c : ℂ) R).piecewise F (fun _ => 0)
  have hA := h.positiveScale
  have hP := mul_pos hA h.positiveRadius
  have hScale : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne hA.le
  have hl : l < a := by dsimp [l]; linarith
  have hr : r < R := by dsimp [r, R]; linarith
  have hArc (t : ℝ) (ht : t ∈ Icc l a) : (t : ℂ) ∈ ball (c : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    dsimp [c, r]
    exact ⟨by linarith only [ht.1, hP], by linarith only [ht.2, hP]⟩
  have hSlit {z : ℂ} (hz : z ∈ ball (c : ℂ) R) : z + 2 * (a : ℂ) ∈ slitPlane := by
    left
    have hRe := neg_le_abs (z.re - c)
    have hRe' := Complex.abs_re_le_norm (z - (c : ℂ))
    rw [sub_re, ofReal_re] at hRe'
    rw [mem_ball, dist_eq_norm] at hz
    norm_num [add_re, mul_re]
    dsimp [R, c, l] at hz ⊢
    dsimp [c, l] at hRe hRe'
    linarith [hRe.trans (hRe'.trans hz.le)]
  have hF : AnalyticOnNhd ℂ F (ball (c : ℂ) R) := by
    intro z hz
    exact (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx (-1) (hSlit hz)) i) j).sub
      (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx 2 (hSlit hz)) i) j)
  have hf : AnalyticOnNhd ℂ f (ball (c : ℂ) R) := by
    intro z hz
    apply (hF z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (piecewise_eq_of_mem _ _ _ hw).symm
  have hfm : Measurable f :=
    hF.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  have hLoc := (tendsto_mul_straightCauchy_at_endpoint hl hq hArc hr hfm hf).const_mul
    ((2 * (Real.pi : ℂ) * I)⁻¹)
  rw [mul_zero] at hLoc
  apply hLoc.congr
  intro z
  have hEq : (∫ t in Icc l a, f (t : ℂ) / ((t : ℂ) - z)) =
      ∫ t in Icc l a, F (t : ℂ) / ((t : ℂ) - z) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' := ball_subset_ball hr.le (hArc t ht)
    simp only [f, piecewise_eq_of_mem _ _ _ ht']
  rw [hEq]
  unfold actualDividedPositiveSegmentCauchy
  change _ * ((z - (q : ℂ)) * _) = (z - (q : ℂ)) * (_ * _)
  ring

end WP.Analysis.PainleveKapaevSaddleActual
