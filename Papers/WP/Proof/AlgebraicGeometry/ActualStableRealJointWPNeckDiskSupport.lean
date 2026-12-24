import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskMoving

/-! The final return is the identity as a germ at every prescribed cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

include hφ in
theorem mark_support (hA : ∀ z, φ z ∉ range p → z = 0 ∨ z = 1 / 2) (i : Fin n) :
    (∀ t, diskSpin φ t (E (referenceCentre P i)) = E (referenceCentre P i) ∨
      E (referenceCentre P i) = φ (1 / 2)) ∧
    diskSpin φ 1 =ᶠ[𝓝 (E (referenceCentre P i))] id := by
  by_cases h : E (referenceCentre P i) ∈ range φ
  · obtain ⟨z,hz⟩ := h
    have hp : φ z ∉ range p := fun he => (reference_range P E _).mpr he i hz
    rw [← hz]
    have hs := hA _ hp
    constructor
    · intro t
      rcases hs with rfl|rfl
      · left
        rw [diskSpin_read φ hφ]
        simp [spin]
      exact Or.inr rfl
    have hu : z ∈ ball (0 : ℂ) (3 / 4) := by
      rw [mem_ball_zero_iff]
      rcases hs with rfl|rfl <;> norm_num
    filter_upwards [hφ.isOpenMap.image_mem_nhds (isOpen_ball.mem_nhds hu)] with x hx
    obtain ⟨u,hu',rfl⟩ := hx
    rw [diskSpin_read φ hφ,← inner_end,inner_fixed _ (mem_ball_zero_iff.mp hu').le]
    rfl
  have hc := ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isClosed
  have ht : E (referenceCentre P i) ∉ φ '' closedBall (0 : ℂ) 1 :=
    fun he => h (image_subset_range _ _ he)
  refine ⟨fun t => Or.inl (diskSpin_out φ hφ t (fun he => h (image_subset_range _ _ he))),?_⟩
  filter_upwards [hc.isOpen_compl.eventually_mem ht] with x hx
  exact diskSpin_out φ hφ _ (fun he => hx (image_mono ball_subset_closedBall he))

omit [T2Space M] in
include hφ in
theorem diskSpin_start (x : M) : diskSpin φ 0 x = x := by
  by_cases h : x ∈ range φ
  · obtain ⟨z,rfl⟩ := h
    rw [diskSpin_read φ hφ,spin_start]
  exact diskSpin_out φ hφ _ (fun he => h (image_subset_range _ _ he))

omit [T2Space M] in
include hφ in
theorem diskSpin_label (t : ℝ) : diskSpin φ t (φ (1 / 2)) = φ ((circleParam t : ℂ) * (1/2)) := by
  rw [diskSpin_read φ hφ,spin,taper_one (by norm_num),mul_one]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
