import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskSpin

/-! One rotation about the inner disk preserves the actual set of labels. -/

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

local notation "A₀" => φ '' ball (0 : ℂ) 1
local notation "B₀" => φ '' closedBall (0 : ℂ) 1


variable (hpos : ∀ γ : ℂ → ℍ, γ 0 = a.axis 0 →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0 → (∃ δ : ℝ, 0 < δ ∧ InjOn γ (ball 0 δ)) →
    positive (invFun φ ∘ (E ∘ referenceProjection R) ∘ γ))

include hφ in
theorem fixed_disk_centres (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (i : Fin n) : turnMap φ hφ 1 (E (referenceCentre P i)) = E (referenceCentre P i) := by
  by_cases h : E (referenceCentre P i) ∈ A₀
  · obtain ⟨u,hu,he⟩ := h
    have hm : ‖u‖ ≤ 3 / 4 := le_of_not_gt fun h' =>
      (reference_range P E (φ u)).mpr (hA u h' (mem_ball_zero_iff.mp hu).le) i he
    rw [← he]
    change diskSpin φ 1 (φ u) = _
    rw [diskSpin_read φ hφ,← inner_end,inner_fixed _ hm]
  exact diskSpin_out φ hφ 1 h

include P hr hφ hpos in
theorem closed_turn (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p) :
    ∃ l : ℍ ≃ₜ ℍ,
      (∀ z, p (l z) = diskSpin φ 1 (p z)) ∧
      (∀ w ∈ componentStabilizer a s.left, ∀ x : ℍ, l ((w : PSL2) • x) = (w : PSL2) • l x) ∧
      ∀ w ∈ componentStabilizer a s.right, ∀ x : ℍ,
        l ((w : PSL2) • x) = ((a.deck⁻¹ * w * a.deck : Word) : PSL2) • l x :=
  lifted_turn P E s φ hφ ρ hr hpos hA (turnMap φ hφ 1) (fixed_disk_centres P E φ hφ hA)
    (fun _ hx => diskSpin_out φ hφ 1 hx) (diskSpin_read φ hφ 1)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
