import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.LocalIntegral
import Papers.WP.Proof.Spectral.Funnel.ZetaParameter.Regularized
import Papers.WP.Proof.Spectral.Funnel.ZetaRegularization.Complete
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Weighted

/-! The actual near-pinching error integral. Only LOCAL spectral compact
bounds are used. The real zero extension is an integrand convention. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ZetaSplit
open WP WP.External WP.V5.Spectral ModelZeta ZetaRegularization
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open MeasureTheory Set Complex Metric
open scoped _root_.Topology

def errorExtension (Z : Waist → ℂ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  if hs : 0 < s then regularizedError (Z ⟨s, hs⟩) s z else 0

def nearIntegrand (Z : Waist → ℂ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  if 1 / 2 < z.re then
    if 0 < s then (FunnelLaplace.waistWeight s : ℂ) *
      (waistLogSeries s z + errorExtension Z z s) else 0 else 0

def nearRemainder (Z : Waist → ℂ → ℂ) (S : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Ioc (0 : ℝ) S, nearIntegrand Z z s

lemma near_integrand_measurable (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) (z : ℂ) :
    Measurable (nearIntegrand Z z) := by
  by_cases hz : 1 / 2 < z.re
  · have he : nearIntegrand Z z = (fun s : ℝ => if 0 < s then
        (FunnelLaplace.waistWeight s : ℂ) * (waistLogSeries s z + errorExtension Z z s) else 0) := by
      funext s
      exact ite_eq_left hz
    rw [he]
    exact Measurable.ite measurableSet_Ioi
      ((Complex.continuous_ofReal.comp FunnelLaplace.waistWeight_continuous).measurable.mul
        ((WaistLog.waist_series_measurable z).add
          (ZetaParameter.actual_error_positive_extension_measurable Z hZ ⟨z, hz⟩))) measurable_const
  · have he : nearIntegrand Z z = (fun _ : ℝ => (0 : ℂ)) := by
      funext s
      exact ite_eq_right hz
    rw [he]
    exact measurable_const

lemma waist_series_analytic (s : ℝ) (hs : 0 < s) :
    AnalyticOnNhd ℂ (waistLogSeries s) (rightHalfPlane (1 / 2)) := by
  have hD : AnalyticOnNhd ℂ (waistFactor s) (rightHalfPlane 0) :=
    (waist_factor_differentiableOn s hs).analyticOnNhd (rightHalfPlane_isOpen 0)
  have hlog : AnalyticOnNhd ℂ (logDeriv (waistFactor s)) (rightHalfPlane 0) :=
    hD.deriv.div hD (fun z hz => waist_factor_ne_zero s hs z hz)
  have he : EqOn (waistLogSeries s) (logDeriv (waistFactor s)) (rightHalfPlane (1 / 2)) := by
    intro z hz
    exact (waist_logDeriv_eq_source_series s hs z (by have h : 1 / 2 < z.re := hz; change 0 < z.re; linarith)).symm
  exact (analyticOnNhd_congr (rightHalfPlane_isOpen (1 / 2)) he).2
    (hlog.mono (by intro z hz; have h : 1 / 2 < z.re := hz; change 0 < z.re; linarith))

section Slices
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include D F hZ


lemma near_integrand_analytic_of_slices (s : ℝ) :
    AnalyticOnNhd ℂ (fun z => nearIntegrand Z z s) (rightHalfPlane (1 / 2)) := by
  by_cases hs : 0 < s
  · have he : EqOn (fun z => nearIntegrand Z z s)
        (fun z => (FunnelLaplace.waistWeight s : ℂ) *
          (waistLogSeries s z + regularizedError (Z ⟨s, hs⟩) s z))
          (rightHalfPlane (1 / 2)) := by
      intro z hz
      change 1 / 2 < z.re at hz
      simp only [nearIntegrand, ite_eq_left hz, ite_eq_left hs, errorExtension, dite_eq_left hs]
    apply (analyticOnNhd_congr (rightHalfPlane_isOpen (1 / 2)) he).2
    have hE := (source_actual_zeta_regularization_complete_of_slices D F Z hZ).1 ⟨s, hs⟩
    exact analyticOnNhd_const.mul ((waist_series_analytic s hs).add hE.1)
  · have he : (fun z => nearIntegrand Z z s) = fun _ : ℂ => 0 := by
      funext z
      simp only [nearIntegrand, ite_eq_right hs, ite_self]
    rw [he]
    exact analyticOnNhd_const

/-- The original near-waist integrand has an actual integrable majorant
on every spectral compact disk, uniformly down to physical waist zero. -/
theorem near_integrand_local_majorant_of_slices (S : ℝ) (hS : 0 < S) :
    ∀ z ∈ rightHalfPlane (1 / 2), ∃ r : ℝ, 0 < r ∧
      closedBall z (2 * r) ⊆ rightHalfPlane (1 / 2) ∧
      ∃ Q : ℝ → ℝ, Integrable Q (volume.restrict (Ioc 0 S)) ∧
        ∀ᵐ s ∂(volume.restrict (Ioc 0 S)), ∀ q ∈ closedBall z (2 * r),
          ‖nearIntegrand Z q s‖ ≤ Q s := by
  intro z hz
  change 1 / 2 < z.re at hz
  let r : ℝ := (z.re - 1 / 2) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hK : closedBall z (2 * r) ⊆ rightHalfPlane (1 / 2) := by
    intro q hq
    have hh := IntegratedAnalytic.re_lower_of_dist_le (mem_closedBall.mp hq)
    change 1 / 2 < q.re
    dsimp [r] at hh
    linarith
  obtain ⟨M, hM, hE⟩ := actual_regularized_error_uniform_compact_of_slices D F Z hZ S hS (closedBall z (2 * r)) (isCompact_closedBall z (2 * r)) hK
  let C : ℝ := WaistLog.waistLogConstant (1 / 2) S
  let Q : ℝ → ℝ := fun s => FunnelLaplace.waistWeight s * C * (1 + |Real.log s|) +
    |FunnelLaplace.waistWeight s| * M
  have hw : IntegrableOn (fun s => |FunnelLaplace.waistWeight s| * M) (Ioc 0 S) :=
    ((FunnelLaplace.waistWeight_continuous.abs.mul continuous_const).intervalIntegrable 0 S).1
  refine ⟨r, hr, hK, Q, (FunnelLaplace.log_weight_integrable S C).add hw, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  intro q hq
  have hqr : 1 / 2 < q.re := hK hq
  have hw0 := FunnelLaplace.waistWeight_nonneg hs.1.le
  have hds := WaistLog.waist_series_logarithmic_bound (1 / 2) S s (by norm_num) hs.1 hs.2 q hqr.le
  have he := hE ⟨s, hs.1⟩ hs.2 q hq
  simp only [nearIntegrand, ite_eq_left hqr, ite_eq_left hs.1,
    errorExtension, dite_eq_left hs.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw0]
  calc
    _ ≤ FunnelLaplace.waistWeight s * (C * (1 + |Real.log s|) + M) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hds he)) hw0
    _ = Q s := by dsimp [Q]; rw [abs_of_nonneg hw0]; ring
theorem near_integrand_integrable_of_slices (S : ℝ) (hS : 0 < S) (z : ℂ)
    (hz : z ∈ rightHalfPlane (1 / 2)) :
    IntegrableOn (nearIntegrand Z z) (Ioc 0 S) := by
  obtain ⟨r, hr, _hK, Q, hQ, hb⟩ :=
    near_integrand_local_majorant_of_slices D F Z hZ S hS z hz
  exact hQ.mono' (near_integrand_measurable Z hZ z).aestronglyMeasurable.restrict
    (hb.mono (fun s hs => hs z (mem_closedBall_self (by positivity))))

/-- Holomorphy of the actual near-pinching remainder on Re z > 1/2.
No uniform bound in a whole vertical strip is required. -/
theorem near_remainder_analytic_of_slices (S : ℝ) (hS : 0 < S) :
    AnalyticOnNhd ℂ (nearRemainder Z S) (rightHalfPlane (1 / 2)) :=
  analytic_integral_of_local_majorant (volume.restrict (Ioc 0 S)) (nearIntegrand Z)
    (rightHalfPlane (1 / 2)) (rightHalfPlane_isOpen (1 / 2))
    (fun z => (near_integrand_measurable Z hZ z).aestronglyMeasurable.restrict)
    (near_integrand_analytic_of_slices D F Z hZ)
    (near_integrand_local_majorant_of_slices D F Z hZ S hS)

end Slices

section Compatibility
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include G H A Bsrc Wsrc Dsrc F hZ

lemma near_integrand_analytic (s : ℝ) :
    AnalyticOnNhd ℂ (fun z => nearIntegrand Z z s) (rightHalfPlane (1 / 2)) :=
  near_integrand_analytic_of_slices Dsrc.slices F Z hZ s

theorem near_integrand_local_majorant (S : ℝ) (hS : 0 < S) :
    ∀ z ∈ rightHalfPlane (1 / 2), ∃ r : ℝ, 0 < r ∧
      closedBall z (2 * r) ⊆ rightHalfPlane (1 / 2) ∧
      ∃ Q : ℝ → ℝ, Integrable Q (volume.restrict (Ioc 0 S)) ∧
        ∀ᵐ s ∂(volume.restrict (Ioc 0 S)), ∀ q ∈ closedBall z (2 * r),
          ‖nearIntegrand Z q s‖ ≤ Q s :=
  near_integrand_local_majorant_of_slices Dsrc.slices F Z hZ S hS

theorem near_integrand_integrable (S : ℝ) (hS : 0 < S) (z : ℂ)
    (hz : z ∈ rightHalfPlane (1 / 2)) :
    IntegrableOn (nearIntegrand Z z) (Ioc 0 S) :=
  near_integrand_integrable_of_slices Dsrc.slices F Z hZ S hS z hz

theorem near_remainder_analytic (S : ℝ) (hS : 0 < S) :
    AnalyticOnNhd ℂ (nearRemainder Z S) (rightHalfPlane (1 / 2)) :=
  near_remainder_analytic_of_slices Dsrc.slices F Z hZ S hS

end Compatibility

end WP.V5.Spectral.ZetaSplit
