import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBeltrami

/-! Local inversion on any genuine ordinary holomorphic disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



open MeasureTheory WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped ENNReal
local notation "𝔻₀" => ball (0 : ℂ) 1

variable [ChartedSpace ℂ M]

def OrdinaryDisk (ψ : ℂ → M) : Prop :=
  ∀ z ∈ 𝔻₀, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ z ∧ ∃ U ∈ 𝓝 z, InjOn ψ U

theorem cover_post {ψ φ : ℂ → M} {F H : ℂ → ℂ} {z : ℂ} (hψ : OrdinaryDisk ψ)
    (ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (F z)) (hc : ContinuousAt H z) (hz : H z ∈ 𝔻₀)
    (he : ψ ∘ H =ᶠ[𝓝 z] φ ∘ F) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B (F z) ∧ H =ᶠ[𝓝 z] B ∘ F := by
  obtain ⟨h,U,hu,hi⟩ := hψ _ hz
  let e := chartAt ℂ (ψ (H z))
  have hm : ψ (H z) ∈ e.source := mem_chart_source ℂ _
  have hh := (contMDiffAt_iff.mp h).2
  change ContDiffWithinAt ℂ ω (e ∘ ψ) (range (𝓘(ℂ) : ℂ → ℂ)) (H z) at hh
  have hg := (hh.contDiffAt (by simp)).analyticAt
  have hv := h.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hm)
  have hn : deriv (e ∘ ψ) (H z) ≠ 0 :=
    Uniformization.deriv_ne_zero_of_injOn hg (inter_mem hu hv)
      (fun _ hx _ hy h' => hi hx.1 hy.1 (e.injOn hx.2 hy.2 h'))
  have hf := (contMDiffAt_iff.mp ha).2
  change ContDiffWithinAt ℂ ω ((chartAt ℂ (φ (F z))) ∘ φ) (range (𝓘(ℂ) : ℂ → ℂ)) (F z) at hf
  have he' : ψ (H z) = φ (F z) := he.self_of_nhds
  rw [← he'] at hf
  have hk : AnalyticAt ℂ (e ∘ φ) (F z) := (hf.contDiffAt (by simp)).analyticAt
  refine ⟨_,(hg.analyticAt_localInverse hn).comp_of_eq hk (congrArg e he'.symm),?_⟩
  filter_upwards [he,hc.eventually (hg.hasStrictDerivAt.eventually_left_inverse hn)] with x hx hx'
  change ψ (H x) = φ (F x) at hx
  simpa only [comp_apply,hx] using hx'.symm

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
