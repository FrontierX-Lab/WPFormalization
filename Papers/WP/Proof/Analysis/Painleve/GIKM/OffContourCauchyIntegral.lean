import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Holomorphic Cauchy integrals of integrable densities supported on a closed contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Metric Set
open scoped Topology

/-- The Cauchy integral of the density including the oriented line element. -/
def offContourCauchyIntegral {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (γ g : T → ℂ) (z : ℂ) : ℂ :=
  ∫ t, g t / (γ t - z) ∂μ

private lemma aeStronglyMeasurable_div_complex {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {g h : T → ℂ} (hg : AEStronglyMeasurable g μ) (hh : Measurable h) :
    AEStronglyMeasurable (fun t => g t / h t) μ := by
  have hInv : Measurable (fun t => (h t)⁻¹) := by
    convert (measurable_const (a := (1 : ℂ))).div hh using 1
    funext t
    exact (one_div (h t)).symm
  apply (hg.mul hInv.aestronglyMeasurable).congr
  exact ae_of_all _ fun t => (div_eq_mul_inv (g t) (h t)).symm

/-- The literal Cauchy integral is holomorphic on the complement of any closed
set that contains the contour almost everywhere. -/
theorem offContourCauchyIntegral_analytic {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {γ g : T → ℂ} {K : Set ℂ}
    (hγ : Measurable γ) (hg : Integrable g μ) (hK : IsClosed K)
    (hs : ∀ᵐ t ∂μ, γ t ∈ K) :
    AnalyticOnNhd ℂ (offContourCauchyIntegral μ γ g) Kᶜ := by
  apply DifferentiableOn.analyticOnNhd _ hK.isOpen_compl
  intro z hz
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  let F (w : ℂ) (t : T) := g t / (γ t - w)
  let D (w : ℂ) (t : T) := g t / (γ t - w) ^ 2
  have hAway (t : T) (ht : γ t ∈ K) : r ≤ ‖γ t - z‖ := by
    apply le_of_not_gt
    intro hr'
    exact (hBall (show γ t ∈ ball z r from by simpa only [mem_ball, dist_eq_norm] using hr')) ht
  have hLower (w : ℂ) (hw : w ∈ ball z (r / 2)) (t : T) (ht : γ t ∈ K) :
      r / 2 ≤ ‖γ t - w‖ := by
    have h := norm_sub_le (γ t - w) (z - w)
    have hdist : ‖z - w‖ < r / 2 := by
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hw
    rw [show γ t - w - (z - w) = γ t - z by ring] at h
    linarith only [hAway t ht, h, hdist]
  have hF (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    aeStronglyMeasurable_div_complex hg.aestronglyMeasurable (hγ.sub_const w)
  have hD : AEStronglyMeasurable (D z) μ :=
    aeStronglyMeasurable_div_complex hg.aestronglyMeasurable ((hγ.sub_const z).pow_const 2)
  have hInt : Integrable (F z) μ := by
    refine (hg.norm.div_const r).mono' (hF z) (hs.mono fun t ht => ?_)
    change ‖g t / (γ t - z)‖ ≤ ‖g t‖ / r
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hAway t ht)
  have hBound : ∀ᵐ t ∂μ, ∀ w ∈ ball z (r / 2),
      ‖D w t‖ ≤ ‖g t‖ / (r / 2) ^ 2 := by
    refine hs.mono fun t ht w hw => ?_
    change ‖g t / (γ t - w) ^ 2‖ ≤ _
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (hLower w hw t ht) 2)
  have hDeriv : ∀ᵐ t ∂μ, ∀ w ∈ ball z (r / 2), HasDerivAt (F · t) (D w t) w := by
    refine hs.mono fun t ht w hw => ?_
    have hn : γ t - w ≠ 0 :=
      norm_pos_iff.mp ((by positivity : 0 < r / 2).trans_le (hLower w hw t ht))
    apply ((hasDerivAt_const w (g t)).div ((hasDerivAt_id w).const_sub (γ t)) hn).congr_deriv
    dsimp [D]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z (by positivity : 0 < r / 2)) (Eventually.of_forall hF) hInt
    hD hBound (hg.norm.div_const ((r / 2) ^ 2)) hDeriv).2.differentiableAt.differentiableWithinAt

/-- On any direction where distance from the contour grows proportionally to the
spectral modulus, the first coefficient of the Cauchy integral is its oriented mass. -/
theorem tendsto_mul_offContourCauchyIntegral {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {γ g : T → ℂ} (hγ : Measurable γ) (hg : Integrable g μ)
    {L : Filter ℂ} [L.IsCountablyGenerated]
    (hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop)
    {d : ℝ} (hd : 0 < d)
    (hSep : ∀ᶠ z in L, ∀ᵐ t ∂μ, d * ‖z‖ ≤ ‖γ t - z‖) :
    Tendsto (fun z => z * offContourCauchyIntegral μ γ g z) L (𝓝 (-∫ t, g t ∂μ)) := by
  have hLarge : ∀ᶠ z in L, 1 ≤ ‖z‖ := hInf.eventually_ge_atTop 1
  let F (z : ℂ) (t : T) := z * (g t / (γ t - z))
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    (aeStronglyMeasurable_div_complex hg.aestronglyMeasurable (hγ.sub_const z)).const_mul z
  have hBound : ∀ᶠ z in L, ∀ᵐ t ∂μ, ‖F z t‖ ≤ ‖g t‖ / d := by
    filter_upwards [hLarge, hSep] with z hz hsz
    refine hsz.mono fun t ht => ?_
    have hz₀ : 0 < ‖z‖ := zero_lt_one.trans_le hz
    change ‖z * (g t / (γ t - z))‖ ≤ _
    rw [norm_mul, norm_div, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hd hz₀) ht).trans_eq ?_
    field_simp [hd.ne', hz₀.ne']
  have hPoint : ∀ᵐ t ∂μ, Tendsto (F · t) L (𝓝 (-g t)) := by
    apply ae_of_all
    intro t
    have hInv : Tendsto (fun z : ℂ => z⁻¹) L (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hInf
    have hDen : Tendsto (fun z : ℂ => γ t * z⁻¹ - 1) L (𝓝 (-1)) := by
      simpa only [mul_zero, zero_sub] using (tendsto_const_nhds.mul hInv).sub
        (tendsto_const_nhds (x := (1 : ℂ)))
    have h := (tendsto_const_nhds (x := g t)).div hDen (by norm_num)
    rw [div_neg, div_one] at h
    apply h.congr'
    filter_upwards [hLarge] with z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
    have he : γ t * z⁻¹ - 1 = (γ t - z) / z := by field_simp [hn]
    change g t / (γ t * z⁻¹ - 1) = z * (g t / (γ t - z))
    rw [he, div_div_eq_mul_div]
    ring
  simpa only [F, integral_const_mul, integral_neg, offContourCauchyIntegral] using
    (tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ / d)
      (Eventually.of_forall hF) hBound (hg.norm.div_const d) hPoint)

end WP.Analysis.PainleveCauchyActual
