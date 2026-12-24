import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Spectral.ActualSmoothL2.Support

/-! The actual surface admits positive unit-mass smooth tests confined to
arbitrarily small metric balls, on the original quotient area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

private theorem actual_normalized_test_lift_smooth {u : ActualPDE.Surface Γ → ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hupper := (real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiffAt_ofComplex hz')).of_le
    (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
  have hproj := (real_contMDiffAt_of_complex
    (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex z))).of_le
    (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
  have h := ((hu _).comp z (hproj.comp z hupper)).contDiffAt
  have he : (fun w => u (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 z]
      ActualPDE.zeroExtendedLift Γ u := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz'] with w hw
    have hw' : 0 < w.im := hw
    simp only [ActualPDE.zeroExtendedLift, dite_eq_left hw', UpperHalfPlane.ofComplex_apply_of_im_pos hw']
  exact (h.congr_of_eventuallyEq he.symm).contDiffWithinAt

/-- Positive smooth unit-mass tests for the literal quotient measure,
with their support in a prescribed ball. -/
theorem exists_original_positive_local_test (x : Q) {ε : ℝ} (hε : 0<ε) :
    ∃ ρ : Q→ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      Function.support ρ ⊆ Metric.ball x ε ∧
      (∀ y, 0≤ρ y) ∧ (∫ y,ρ y ∂μ)=1 ∧
      ActualPDE.IsSmoothSquareIntegrable Γ (fun y => (ρ y:ℂ)) := by
  let A := (Metric.ball x (ε/2))ᶜ
  let B := Metric.closedBall x (ε/4)
  have hA : IsClosed A := Metric.isOpen_ball.isClosed_compl
  have hB : IsClosed B := Metric.isClosed_closedBall
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hyA hyB
    exact hyA (Metric.closedBall_subset_ball (by linarith) hyB)
  obtain ⟨η,hZero,hOne,hNon⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ,ℂ) (n := (⊤ : ℕ∞)) hA hB hDis
  have hSupp : Function.support η ⊆ Metric.ball x (ε/2) := by
    intro y hy
    by_contra h
    exact hy (hZero h)
  have hComp : HasCompactSupport η := by
    apply (isCompact_closedBall x (ε/2)).of_isClosed_subset isClosed_closure
    apply closure_minimal (hSupp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hI : Integrable (η : Q→ℝ) μ := η.contMDiff.continuous.integrable_of_hasCompactSupport hComp
  let _ : (μ).IsOpenPosMeasure := WP.V5.Spectral.ActualSmoothL2.actual_area_open_positive Γ
  let A₀ : ℝ := ∫ y, η y ∂μ
  have hA₀ : 0<A₀ := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (hNon y).1) hI).mpr
    apply (Metric.measure_ball_pos μ x (by positivity : 0<ε/4)).trans_le
    apply measure_mono
    intro y hy
    exact (show η y≠0 from (hOne (Metric.ball_subset_closedBall hy)).trans_ne zero_ne_one.symm)
  let ρ (y : Q) := A₀⁻¹*η y
  have hρ : Continuous ρ := continuous_const.mul η.contMDiff.continuous
  have hρSupp : Function.support ρ ⊆ Function.support η := by
    intro y hy
    contrapose hy
    exact not_not_intro (show ρ y=0 by simp [ρ,Function.notMem_support.mp hy])
  have hρComp : HasCompactSupport ρ :=
    hComp.mono' (hρSupp.trans (subset_tsupport η))
  refine ⟨ρ,hρ,hρComp,hρSupp.trans (hSupp.trans (Metric.ball_subset_ball (by linarith))),
    fun y => mul_nonneg (inv_nonneg.mpr hA₀.le) (hNon y).1,?_,?_⟩
  · unfold ρ
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hA₀.ne'
  · have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) (fun y : Q => (ρ y:ℂ)) := by
      have hReal : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤ : ℕ∞) ρ :=
        contMDiff_const.mul η.contMDiff
      exact Complex.ofRealCLM.contDiff.contMDiff.comp hReal
    refine ⟨actual_normalized_test_lift_smooth Γ hs,?_⟩
    exact hs.continuous.memLp_of_hasCompactSupport (hρComp.comp_left Complex.ofReal_zero)

end WP.V5.Stage1.RegularizedHeat
