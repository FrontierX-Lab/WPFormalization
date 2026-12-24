import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafTrajectoryCharts
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Smoothness and first integrals of genuine ambient trajectories. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Bundle

namespace WP.Spectral.RelativeGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual velocity is the given vector field applied to unit time. -/
theorem manifold_integral_curve_velocity {v : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (t : ℝ) : mfderiv% γ t (1 : ℝ) = v (γ t) := by
  rw [(hγ t).mfderiv]
  change (1 : ℝ) • v (γ t) = v (γ t)
  exact one_smul ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- A differentiable scalar first integral stays constant on each genuine
whole ambient trajectory when its differential annihilates the field. -/
theorem manifold_integral_curve_preserves_first_integral
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ v)
    (f : M → ℝ) (hf : MDiff f) (hTang : ∀ x, (mfderiv% f x) (v x) = 0) :
    ∀ t, f (γ t) = f (γ 0) := by
  have hAt (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have hM := (hf (γ t)).hasMFDerivAt.comp t (hγ t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at hM
    have h := hM.hasDerivAt
    have he : ((mfderiv% f (γ t)) ∘L
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v (γ t)))) (1 : ℝ) = 0 := by
      change (mfderiv% f (γ t)) ((1 : ℝ) • v (γ t)) = 0
      simpa using hTang (γ t)
    exact he ▸ h
  exact fun t => is_const_of_deriv_eq_zero (fun s => (hAt s).differentiableAt)
    (fun s => (hAt s).deriv) t 0

variable [BoundarylessManifold I M]

set_option backward.isDefEq.respectTransparency false in
/-- A smooth ambient vector field has smooth genuine trajectories,
using the ordinary smooth ODE in one preferred chart near each time. -/
theorem contMDiff_manifold_integral_curve_of_smooth
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff ∞ (fun x => (⟨x,v x⟩ : TangentBundle I M))) : CMDiff ∞ γ := by
  intro t
  let x₀ := γ t
  let e := extChartAt I x₀
  let D := interior e.target
  let g (p : E) := tangentCoordChange I (e.symm p) x₀ (e.symm p) (v (e.symm p))
  let T := trivializationAt E (TangentSpace I) x₀
  have hC : CMDiff[T.baseSet] ∞ (fun x => (T ⟨x,v x⟩).2) :=
    (T.contMDiffOn_section_baseSet_iff).mp hv.contMDiffOn
  have hG : ContDiffOn ℝ ∞ g D := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply hC.comp ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).mono interior_subset)
    intro z hz
    change e.symm z ∈ (chartAt H x₀).source
    rw [← extChartAt_source I x₀]
    exact e.map_target (interior_subset hz)
  let U := γ ⁻¹' (e.source ∩ e ⁻¹' D)
  have hU : IsOpen U := ((continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source _) isOpen_interior).preimage hγ.continuous
  have htU : t ∈ U := ⟨mem_extChartAt_source _,
    (I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀)))⟩
  let p := e ∘ γ
  have hDeriv (s : ℝ) (hs : s ∈ U) : HasDerivAt p (g (p s)) s := by
    have hg := (hγ.isMIntegralCurveOn univ).hasDerivWithinAt (t₀ := t) (mem_univ s) hs.1
    have he : e.symm (e (γ s)) = γ s := e.left_inv hs.1
    dsimp [g,p,comp_apply]
    rw [he]
    exact hg.hasDerivAt univ_mem
  have hP : ContDiffOn ℝ ∞ p U := contDiffOn_of_smooth_autonomous_derivative g D hG p U hU
    (fun _ hs => hs.2) hDeriv
  have hQ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,E) ∞ p t :=
    (hP t htU).contDiffAt (hU.mem_nhds htU) |>.contMDiffAt
  have hInv : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (p t) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀ _ (interior_subset htU.2)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp htU.2)
  apply (hInv.comp t hQ).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds htU] with s hs
  exact (e.left_inv hs.1).symm

end WP.Spectral.RelativeGeodesic
