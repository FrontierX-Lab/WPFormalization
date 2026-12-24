import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalAnalyticCauchyDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.OffContourCauchyIntegral

/-! A closed contour with locally analytic density has the local jump of the
constant-density Cauchy kernel multiplied by that same analytic density. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Metric Set
open scoped Topology

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem integrable_div_off_closed_contour {γ g : T → ℂ} {K : Set ℂ}
    (hγ : Measurable γ) (hg : Integrable g μ) (hK : IsClosed K)
    (hγK : ∀ᵐ t ∂μ, γ t ∈ K) {z : ℂ} (hz : z ∉ K) :
    Integrable (fun t => g t / (γ t - z)) μ := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  have hInv : Measurable (fun t => (γ t - z)⁻¹) := by
    convert (measurable_const (a := (1 : ℂ))).div (hγ.sub_const z) using 1
    funext t
    exact (one_div (γ t - z)).symm
  have hM : AEStronglyMeasurable (fun t => g t / (γ t - z)) μ := by
    apply (hg.aestronglyMeasurable.mul hInv.aestronglyMeasurable).congr
    exact ae_of_all _ fun t => (div_eq_mul_inv (g t) (γ t - z)).symm
  refine (hg.norm.div_const r).mono' hM ?_
  filter_upwards [hγK] with t ht
  have hrγ : r ≤ ‖γ t - z‖ := by
    by_contra! h
    exact (hB (mem_ball.mpr (by simpa only [dist_eq_norm] using h))) ht
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hr hrγ

/-- Off the full contour, removing the local analytic density times the same
constant-density Cauchy integral leaves one holomorphic germ. -/
theorem offContourCauchyIntegral_sub_local_density {γ w f : T → ℂ} {K : Set ℂ}
    (hγ : Measurable γ) (hw : Integrable w μ) (hwf : Integrable (fun t => w t * f t) μ)
    (hK : IsClosed K) (hγK : ∀ᵐ t ∂μ, γ t ∈ K) {p : ℂ} {J : ℂ → ℂ}
    (hJ : AnalyticAt ℂ J p) {R : ℝ} (hR : 0 < R)
    (hTrace : ∀ᵐ t ∂μ, γ t ∈ ball p R → f t = J (γ t)) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p, z ∉ K →
      offContourCauchyIntegral μ γ (fun t => w t * f t) z -
        J z * offContourCauchyIntegral μ γ w z = E z := by
  classical
  obtain ⟨R₀, hR₀, hAn⟩ := eventually_nhds_iff_ball.mp hJ.eventually_analyticAt
  let r := min (R₀ / 2) R
  have hr : 0 < r := lt_min (half_pos hR₀) hR
  have hr₀ : r < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hrR : r ≤ R := min_le_right _ _
  let J₀ := (ball p R₀).piecewise J (fun _ => 0)
  have hJ₀ : AnalyticOnNhd ℂ J₀ (ball p R₀) := by
    intro z hz
    apply (hAn z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    exact (piecewise_eq_of_mem _ _ _ hv).symm
  have hCont : ContinuousOn J (ball p R₀) :=
    fun z hz => (hAn z hz).continuousAt.continuousWithinAt
  have hJ₀m : Measurable J₀ :=
    hCont.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  let S := γ ⁻¹' ball p r
  let K₀ := (ball p r)ᶜ
  let μ₀ := μ.restrict S
  let μ₁ := μ.restrict Sᶜ
  have hS : MeasurableSet S := measurableSet_ball.preimage hγ
  have hIn : ∀ᵐ t ∂μ₀, γ t ∈ ball p r := ae_restrict_mem hS
  have hOut : ∀ᵐ t ∂μ₁, γ t ∈ K₀ := ae_restrict_mem hS.compl
  have hp : p ∈ ball p r := mem_ball_self hr
  have hw₀ := hw.mono_measure (Measure.restrict_le_self (s := S))
  have hw₁ := hw.mono_measure (Measure.restrict_le_self (s := Sᶜ))
  have hwf₁ := hwf.mono_measure (Measure.restrict_le_self (s := Sᶜ))
  let D (z : ℂ) := ∫ t, w t * dslope J₀ (γ t) z ∂μ₀
  have hD : AnalyticAt ℂ D p :=
    (localCauchyDividedDifference_differentiableOn hγ hw₀ hJ₀m hr₀ hJ₀ hIn).analyticOnNhd
      isOpen_ball p hp
  let U := offContourCauchyIntegral μ₁ γ w
  let V := offContourCauchyIntegral μ₁ γ (fun t => w t * f t)
  have hU : AnalyticAt ℂ U p :=
    offContourCauchyIntegral_analytic hγ hw₁ isOpen_ball.isClosed_compl hOut p
      (by simpa only [compl_compl] using hp)
  have hV : AnalyticAt ℂ V p :=
    offContourCauchyIntegral_analytic hγ hwf₁ isOpen_ball.isClosed_compl hOut p
      (by simpa only [compl_compl] using hp)
  refine ⟨fun z => D z + V z - J z * U z, (hD.add hV).sub (hJ.mul hU), ?_⟩
  filter_upwards [ball_mem_nhds p hr] with z hz hzK
  have hne : ∀ᵐ t ∂μ, γ t ≠ z := hγK.mono fun _ ht he => hzK (he ▸ ht)
  have hDen := integrable_div_off_closed_contour hγ hw hK hγK hzK
  have hWDen := integrable_div_off_closed_contour hγ hwf hK hγK hzK
  have hJoin := localCauchy_subtract_analyticDensity hγ hw₀ hJ₀m hr₀ hJ₀ hIn
    hz (ae_mono Measure.restrict_le_self hne) (hDen.mono_measure Measure.restrict_le_self)
  have hE (v : ℂ) (hv : v ∈ ball p r) : J₀ v = J v :=
    piecewise_eq_of_mem _ _ _ (ball_subset_ball hr₀.le hv)
  have hT : ∀ᵐ t ∂μ₀, f t = J₀ (γ t) := by
    filter_upwards [hIn, ae_mono (Measure.restrict_le_self (s := S)) hTrace] with t ht he
    exact (he (ball_subset_ball hrR ht)).trans (hE _ ht).symm
  have hEq : (∫ t, w t * f t / (γ t - z) ∂μ₀) =
      ∫ t, w t * J₀ (γ t) / (γ t - z) ∂μ₀ :=
    integral_congr_ae (hT.mono fun t ht => by simp only [ht])
  rw [hE z hz, ← hEq] at hJoin
  change (∫ t, w t * f t / (γ t - z) ∂μ) -
      J z * (∫ t, w t / (γ t - z) ∂μ) = _
  rw [← integral_add_compl hS hWDen, ← integral_add_compl hS hDen]
  change ((∫ t, w t * f t / (γ t - z) ∂μ₀) + V z) -
      J z * ((∫ t, w t / (γ t - z) ∂μ₀) + U z) = _
  rw [hJoin]
  change (_ + D z + V z) - _ = _
  ring

end WP.Analysis.PainleveCauchyActual
