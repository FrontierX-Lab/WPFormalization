import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalStraightCauchyJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.AnalyticContourJumpCancellation
import Papers.WP.Proof.Analysis.Painleve.GIKM.OffContourCauchyIntegral

/-! Subtraction of a full oriented half-line integral across an interior point. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis

open Complex Filter MeasureTheory Metric Set PainleveCauchyActual
open scoped Topology Interval

/-- An integrable real half-line density remains integrable against its off-real kernel. -/
theorem halfLine_integrable_div_off_real {r : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ici r)) {z : ℂ} (hz : z.im ≠ 0) :
    IntegrableOn (fun t => f t / ((t : ℂ) - z)) (Ici r) := by
  have hMeas : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) := by
    apply (continuous_ofReal.sub continuous_const).inv₀
    intro t he
    change (t : ℂ) - z = 0 at he
    exact hz (by rw [←sub_eq_zero.mp he,ofReal_im])
  refine (hf.norm.div_const |z.im|).mono' ?_ (Eventually.of_forall fun t => ?_)
  · simpa only [div_eq_mul_inv,Pi.mul_def] using
      hf.aestronglyMeasurable.mul hMeas.aestronglyMeasurable
  · rw [norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz)
    simpa only [sub_im,ofReal_im,zero_sub,abs_neg] using abs_im_le_norm ((t : ℂ) - z)

set_option maxHeartbeats 750000 in
-- This proof straightens the same restricted integral on the two analytic sides.
/-- The oriented Cauchy integral over the entire half-line removes the additive jump
of any two holomorphic germs agreeing with its literal local density. -/
theorem halfLine_cauchy_subtraction_germ {q r : ℝ} (hr : r < q)
    {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A (q : ℂ)) (hB : AnalyticAt ℂ B (q : ℂ))
    {f : ℝ → ℂ} (hf : IntegrableOn f (Ici r))
    (hTrace : ∀ᶠ t : ℝ in 𝓝 q, f t = A (t : ℂ) - B (t : ℂ)) :
    let C (z : ℂ) := (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in Ici r, f t / ((t : ℂ) - z)
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (q : ℂ) ∧ ∀ᶠ z in 𝓝 (q : ℂ),
      (0 < z.im → A z - C z = E z) ∧ (z.im < 0 → B z - C z = E z) := by
  classical
  let k : ℂ := 2 * (Real.pi : ℂ) * I
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  obtain ⟨R,hR,hExt⟩ := eventually_nhds_iff_ball.mp (hA.sub hB).eventually_analyticAt
  obtain ⟨δ,hδ,hfLocal⟩ := eventually_nhds_iff_ball.mp hTrace
  let d := min (R/2) (min δ (q-r)) / 2
  have hd : 0 < d := half_pos (lt_min (half_pos hR) (lt_min hδ (sub_pos.mpr hr)))
  have hDR : d < R / 2 := by
    dsimp [d]
    have h := min_le_left (R/2) (min δ (q-r))
    linarith
  have hDδ : d < δ := by
    dsimp [d]
    have h := (min_le_right (R/2) (min δ (q-r))).trans (min_le_left δ (q-r))
    linarith
  have hDr : d < q-r := by
    dsimp [d]
    have h := (min_le_right (R/2) (min δ (q-r))).trans (min_le_right δ (q-r))
    linarith
  let u := q-d
  let v := q+d
  have hu : u < q := by dsimp [u]; linarith
  have hv : q < v := by dsimp [v]; linarith
  have hru : r ≤ u := by dsimp [u]; linarith
  have hArc (t : ℝ) (ht : t ∈ Icc u v) : (t : ℂ) ∈ ball (q : ℂ) (R/2) ∧ t ∈ ball q δ := by
    have hdist : |t-q| ≤ d := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball,dist_eq_norm,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hdist.trans_lt hDR
    · rw [mem_ball,Real.dist_eq]
      exact hdist.trans_lt hDδ
  let g := (ball (q : ℂ) R).piecewise (fun z => A z - B z) (fun _ => 0)
  have hG : AnalyticOnNhd ℂ g (ball (q : ℂ) R) := by
    intro z hz
    apply (hExt z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (piecewise_eq_of_mem _ _ _ hw).symm
  have hCont : ContinuousOn (fun z => A z - B z) (ball (q : ℂ) R) :=
    fun z hz => (hExt z hz).continuousAt.continuousWithinAt
  have hgm : Measurable g := hCont.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  have hgF (t : ℝ) (ht : t ∈ Icc u v) : g (t : ℂ) = f t := by
    have hm : (t : ℂ) ∈ ball (q : ℂ) R := (mem_ball.mp (hArc t ht).1).trans (half_lt_self hR)
    exact (piecewise_eq_of_mem _ _ _ hm).trans (hfLocal t (hArc t ht).2).symm
  let C₀ (ε : ℝ) (z : ℂ) := k⁻¹ * localStraightAnalyticCauchy u v ε g z
  have hC₀ (ε : ℝ) (hε : ε ≠ 0) : AnalyticAt ℂ (C₀ ε) (q : ℂ) := by
    apply analyticAt_const.mul
    exact localStraightAnalyticCauchy_analyticAt hε (by simpa using hu) (by simpa using hv)
      (hArc u ⟨le_rfl,(hu.trans hv).le⟩).1 (hArc v ⟨(hu.trans hv).le,le_rfl⟩).1
      (mem_ball_self (half_pos hR)) (half_lt_self hR) hgm hG
  let μ := (volume : Measure ℝ).restrict (Ici r)
  let S := Ioo u v
  let K : Set ℂ := {z | z.im = 0} ∩ ({z | z.re ≤ u} ∪ {z | v ≤ z.re})
  have hK : IsClosed K := (isClosed_eq continuous_im continuous_const).inter
    ((isClosed_le continuous_re continuous_const).union (isClosed_le continuous_const continuous_re))
  have hQ : (q : ℂ) ∈ Kᶜ := by
    intro hh
    rcases hh.2 with h | h
    · exact hu.not_ge (by simpa using h)
    · exact hv.not_ge (by simpa using h)
  have hKS : ∀ᵐ t : ℝ ∂(μ.restrict Sᶜ), (t : ℂ) ∈ K := by
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioo.compl] with t ht
    have hn : ¬ (u < t ∧ t < v) := ht
    refine ⟨ofReal_im t,?_⟩
    by_cases hu' : u < t
    · exact Or.inr (by simpa using le_of_not_gt (fun h => hn ⟨hu',h⟩))
    · exact Or.inl (by simpa using le_of_not_gt hu')
  let T (z : ℂ) := k⁻¹ * offContourCauchyIntegral (μ.restrict Sᶜ) ofReal f z
  have hfT : Integrable f (μ.restrict Sᶜ) := Integrable.mono_measure
    (show Integrable f μ from hf) Measure.restrict_le_self
  have hT : AnalyticAt ℂ T (q : ℂ) := analyticAt_const.mul <|
    offContourCauchyIntegral_analytic continuous_ofReal.measurable hfT hK hKS _ hQ
  let C (z : ℂ) := k⁻¹ * ∫ t in Ici r, f t / ((t : ℂ) - z)
  have hCeq {z : ℂ} (hz : z ∈ ball (q : ℂ) (R/2)) {ε : ℝ} (hs : 0 < ε*z.im) :
      C z = C₀ ε z + T z := by
    have hi : z.im ≠ 0 := by intro h; simp [h] at hs
    have hSplit := (integral_add_compl (μ := μ) (s := S) measurableSet_Ioo
      (halfLine_integrable_div_off_real hf hi)).symm
    have hS : S ⊆ Ici r := fun t ht => hru.trans ht.1.le
    have hμS : μ.restrict S = volume.restrict S := by
      exact Measure.restrict_restrict_of_subset hS
    unfold C C₀ T offContourCauchyIntegral
    change k⁻¹ * (∫ t, f t / ((t : ℂ) - z) ∂μ) = _
    rw [hSplit,hμS,mul_add]
    congr 2
    rw [localStraightAnalyticCauchy_eq_integral (hu.trans hv) hs
      (hArc u ⟨le_rfl,(hu.trans hv).le⟩).1 (hArc v ⟨(hu.trans hv).le,le_rfl⟩).1
      hz (half_lt_self hR) hgm hG,intervalIntegral.integral_of_le (hu.trans hv).le,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change f t / ((t : ℂ) - z) = g (t : ℂ) / ((t : ℂ) - z)
    rw [hgF t (Ioo_subset_Icc_self ht)]
  have hReal : ∀ᶠ t : ℝ in 𝓝 q,
      A (t : ℂ) - (C₀ 1 (t : ℂ) + T (t : ℂ)) =
        B (t : ℂ) - (C₀ (-1) (t : ℂ) + T (t : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hu hv] with t ht
    have hGf := hgF t (Ioo_subset_Icc_self ht)
    have hj : C₀ 1 (t : ℂ) - C₀ (-1) (t : ℂ) = A (t : ℂ) - B (t : ℂ) := by
      dsimp [C₀]
      rw [←mul_sub,localStraightAnalyticCauchy_jump ht.1 ht.2,←show k = 2 * (Real.pi : ℂ) * I from rfl,
        ←mul_assoc,inv_mul_cancel₀ hk,one_mul,hGf,hfLocal t (hArc t (Ioo_subset_Icc_self ht)).2]
    linear_combination -hj
  let E (z : ℂ) := A z - (C₀ 1 z + T z)
  have hE : AnalyticAt ℂ E (q : ℂ) := hA.sub ((hC₀ 1 one_ne_zero).add hT)
  have hSides : E =ᶠ[𝓝 (q : ℂ)] (fun z => B z - (C₀ (-1) z + T z)) :=
    analytic_germs_eq_of_real_trace hE (hB.sub ((hC₀ (-1) (by norm_num)).add hT)) hReal
  refine ⟨E,hE,?_⟩
  filter_upwards [hSides,ball_mem_nhds (q : ℂ) (half_pos hR)] with z hz hzB
  constructor
  · intro hp
    change A z - C z = E z
    rw [hCeq hzB (show 0 < (1 : ℝ)*z.im by simpa using hp)]
  · intro hn
    change B z - C z = E z
    rw [hCeq hzB (show 0 < (-1 : ℝ)*z.im by simpa using hn),hz]

#print axioms halfLine_cauchy_subtraction_germ

end WP.Analysis
