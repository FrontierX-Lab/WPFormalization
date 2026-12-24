import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskCoordinate

/-! Read the interior full turn on the closed side of the actual axis. -/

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


variable (J : M ≃ₜ M) (j : ℍ ≃ₜ ℍ)
    (hj : ∀ z, E (referenceProjection R (j z)) = J (E (referenceProjection R z)))
    (hj0 : j (a.axis 0) = a.axis 0)

include hφ hj hj0 in
theorem inside_turn (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (ho : ∀ z ∈ componentRegion a c, p z ∈ A₀)
    (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (hspin : ∀ u, J (φ u) = φ (spin 1 u))
    (w : Circle) (hw : p (a.axis 0) = φ w)
    (q : C(I, ℍ)) (hq0 : q 0 = a.axis 0)
    (hq : ∀ t, p (q t) = φ ((circleParam (-(t : ℝ)) : ℂ) * w))
    (d : Word) (hd : q 1 = (d : PSL2) • a.axis 0) :
    ∀ b ∈ componentStabilizer a c, ∀ x : ℍ,
      j ((b : PSL2) • x) = ((d⁻¹ * b * d : Word) : PSL2) • j x := by
  obtain ⟨f,hf⟩ := coordinate_exists E φ hφ
  have hv : Continuous p := E.continuous.comp (projection_local R).continuous
  have hc : IsClosed (B₀) := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have ht : closure (componentRegion a c) ⊆ p ⁻¹' B₀ :=
    closure_minimal (fun z hz => image_mono ball_subset_closedBall (ho z hz))
      (hc.preimage hv)
  have hu (z) (hz : z ∈ closure (componentRegion a c)) :
      φ (f (p z)) = p z ∧ ‖f (p z)‖ ≤ 1 := by
    obtain ⟨u,hu,he⟩ := ht hz
    rw [← he]
    have hh := mem_closedBall_zero_iff.mp hu
    rw [hf u (by linarith)]
    exact ⟨rfl,hh⟩
  let B (v : I × M) := φ (inner v.1.val (f v.2))
  have hb : Continuous B := hφ.continuous.comp (inner_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)))
  refine restricted_transport E J j hj hj0 c hcl B hb ?_ ?_ ?_ q ?_ hq0 d hd
  · intro t z hz
    dsimp only [B]
    rcases le_or_gt ‖f (p z)‖ (3 / 4) with h|h
    · rw [inner_fixed t h,(hu z hz).1]
      exact mem_range_self _
    exact hA _ (by rw [inner_norm]; exact h) (by rw [inner_norm]; exact (hu z hz).2)
  · intro z hz
    exact (congrArg φ (inner_start _)).trans (hu z hz).1
  · intro z hz
    exact (congrArg φ (inner_end _)).trans
      ((hspin _).symm.trans (congrArg J (hu z hz).1))
  intro t
  have hw₀ : ‖(w : ℂ)‖ = 1 := Circle.norm_coe _
  dsimp only [B]
  rw [hq,hw,hf w (by linarith),inner,taper_zero hw₀.ge,zero_sub,mul_neg_one]

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
