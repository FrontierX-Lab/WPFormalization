import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPresent

/-! Choose an ordinary normalization centre outside the translated compact set. -/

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



local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

variable {K : Set ℂ} (hk : IsClosed (φ '' K)) (hd : K ⊆ ball (0 : ℂ) 1)

include P hi ho hk hd in
theorem choose_centre [T2Space M] (h₀ : 0 ∉ K) (F : ℍ ≃ₜ ℍ) :
    ∃ b : ℍ, E (referenceProjection R (F.symm b)) ∉ φ '' K := by
  have hz := mem_ball_self (x := (0 : ℂ)) one_pos
  have hn : φ 0 ∉ φ '' K := by
    rintro ⟨z,h,h'⟩
    exact h₀ (hi (hd h) hz h' ▸ h)
  have hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, φ z ≠ E (referenceCentre P i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases he : φ 0 = E (referenceCentre P i)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with z h h' using
        fun hh => h (hi h' hz (hh.trans he.symm))
    exact ((ho 0 hz).continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,h,h'⟩ := (hu.and (((ho 0 hz).continuousAt.eventually
    (hk.isOpen_compl.eventually_mem hn)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w,hw⟩ := (reference_range P E _).mp h
  refine ⟨F w,?_⟩
  rw [F.symm_apply_apply]
  exact fun hb => h' (hw ▸ hb)

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
