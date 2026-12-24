import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkVelocity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftFamily

/-! Cut the disk Beltrami coefficients down to the support of one motion. -/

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

theorem narrow {S : Set ℂ} (hs : MeasurableSet S) (μ : Coeff) :
    ∃ v : Coeff, v =ᵐ[volume] S.indicator μ := by
  have h : MemLp (S.indicator μ) ⊤ volume := (Lp.memLp μ).indicator hs
  exact ⟨h.toLp _,h.coeFn_toLp⟩

theorem local_cover {S D : Set ℂ} (hm : MeasurableSet S) (hd : S ⊆ D) (ho : IsOpen D)
    {g f : ℂ → ℂ} (hg : ∀ z ∈ D, AnalyticAt ℂ g z ∧ deriv g z ≠ 0)
    (hs : HasCompactSupport f) (hc : ContDiff ℝ 1 f) :
    ∃ μ : ℂ → Coeff, AnalyticAt ℝ μ 0 ∧ μ 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ᵐ z, (z ∈ S →
        dbar (shift g f t) z = μ t z * dz (shift g f t) z) ∧ (z ∉ S → μ t z = 0) := by
  obtain ⟨U,V,h⟩ := local_ratios ho hg hs hc
  obtain ⟨u,hu⟩ := narrow hm U
  obtain ⟨v,hv⟩ := narrow hm V
  obtain ⟨μ,ha,h₀,hμ⟩ := resolve (show AnalyticAt ℝ (id : ℂ → ℂ) 0 from analyticAt_id) rfl u v
  refine ⟨μ,ha,h₀,?_⟩
  filter_upwards [hμ] with t ht
  filter_upwards [ht,h,hu,hv] with z hz hz' hu' hv'
  rw [hu',hv',id_eq] at hz
  by_cases hS : z ∈ S
  · obtain ⟨a,b⟩ := hz' (hd hS)
    rw [indicator_of_mem hS,indicator_of_mem hS,a,b] at hz
    exact ⟨fun _ => shift_equation (hg z (hd hS)).1.differentiableAt
      (hg z (hd hS)).2 (hc.differentiable one_ne_zero (g z)) hz,fun h' => (h' hS).elim⟩
  rw [indicator_of_notMem hS,indicator_of_notMem hS,mul_zero,add_zero,mul_one] at hz
  exact ⟨fun h' => (hS h').elim,fun _ => hz⟩

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
