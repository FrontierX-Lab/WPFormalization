import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPost

/-! Read the displaced universal disk in the support chart of the motion. -/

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

local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

variable {ψ : ℂ → M} (hψ : OrdinaryDisk ψ)
local notation "D₁" => D₀ ∩ ψ ⁻¹' (φ '' D₀)
local notation "g₀" => χ₀ ∘ ψ

include hi ho hψ in
theorem region_open : IsOpen D₁ := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (isOpen_ball.mem_nhds hz.1)
    ((hψ _ hz.1).1.continuousAt.preimage_mem_nhds (disk_image φ hi ho |>.mem_nhds hz.2))

include hi ho hψ in
theorem region_regular (z : ℂ) (hz : z ∈ D₁) :
    AnalyticAt ℂ (g₀) z ∧ deriv (g₀) z ≠ 0 := by
  have ha := ((disk_chart φ hi ho hz.2).comp z (hψ _ hz.1).1).contDiffAt.analyticAt
  obtain ⟨_,U,hu,he⟩ := hψ _ hz.1
  refine ⟨ha,Uniformization.deriv_ne_zero_of_injOn ha
    (inter_mem hu ((region_open φ hi ho hψ).mem_nhds hz)) ?_⟩
  intro a aa b bb h
  apply he aa.1 bb.1
  exact (invFunOn_eq aa.2.2).symm.trans ((congrArg φ h).trans (invFunOn_eq bb.2.2))

include hi ho hψ in
theorem region_germ {f L : ℂ → ℂ} {T : M → M} {ψ' : ℂ → M} {t : ℂ}
    (hψ' : OrdinaryDisk ψ') (hT : ∀ z ∈ D₀, T (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀)
    (he : ∀ z ∈ D₀, ψ' (L z) = T (ψ z)) {z : ℂ} (hz : z ∈ D₁)
    (hc : ContinuousAt L z) (hl : L z ∈ D₀) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B (shift (g₀) f t z) ∧ L =ᶠ[𝓝 z] B ∘ shift (g₀) f t := by
  have hi' (v : ℂ) (hv : v ∈ D₁) : (g₀) v ∈ D₀ := by
    obtain ⟨u,hu,heq⟩ := hv.2
    rw [comp_apply,← heq,hi.leftInvOn_invFunOn hu]
    exact hu
  refine cover_post hψ' (ho _ (hT _ (hi' z hz)).2) hc hl ?_
  filter_upwards [(region_open φ hi ho hψ).eventually_mem hz] with v hv
  rw [comp_apply,he _ hv.1,comp_apply,shift,← (hT _ (hi' v hv)).1]
  exact congrArg T (invFunOn_eq hv.2).symm

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
