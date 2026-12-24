import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskSide

/-! The physical cuff transports both named side groups without reversal. -/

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

open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.CutTree
open Physical.Holonomy.Goldman.Periods

variable {P : PeripheralSystem R.val n} (u : BorderedWP.MarkedRepresentation P 0)
local notation "Γ" => markedImage u
local notation "f₀" => markedReferenceDeckEquiv u
variable {a : PSLAxis R.val} {b : PSLAxis (markedImage u)} (A : CutSides a) (B : CutSides b)
local notation "c₁" => (fun _ : Fin 1 => b)

set_option maxHeartbeats 600000 in
-- Identify both component groups via the singleton tree and the oriented wall pair.
theorem marked_stabilizers (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period)) (hf : b.deck = f₀ a.deck)
    (hn : ∃ d ∈ FN.componentStabilizer a A.left, ¬ Commute a.deck d) :
    (∀ d, f₀ d ∈ FN.componentStabilizer b B.left ↔ d ∈ FN.componentStabilizer a A.left) ∧
    (∀ d, f₀ d ∈ FN.componentStabilizer b B.right ↔ d ∈ FN.componentStabilizer a A.right) := by
  obtain ⟨l,r,hlr,hl,hr,hl',hr',_⟩ :=
    original_marked_single_waist_transports_shore_stabilizers u a A b ha hb hf
  have hs : IsSimpleCut Γ (c₁) :=
    ⟨fun _ => hb,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  let K := actualSingleCutComponentEquiv Γ b
  let W := orderedLiftedWall Γ (c₁) 0 1
  have hW : W.val = axisWall b := by
    simp only [W,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall]
  have hF (c : CutComponent b) (hc : axisWall b ⊆ frontier (FN.componentRegion b c)) :
      W.val ⊆ frontier (CutTree.componentRegion Γ (c₁) (K c)) := by
    rwa [hW,actualSingleCutComponentEquiv_region]
  have hp := same_wall_neighbor_pairs Γ (c₁) hs W hlr
    (actual_single_cuff_tree_readout Γ b B hb).2.1.1 (hW.symm ▸ hl) (hW.symm ▸ hr)
    (hF B.left B.leftFrontier) (hF B.right B.rightFrontier)
  rcases hp with ⟨rfl,rfl⟩|⟨h,_⟩
  · constructor
    · intro d
      rw [←actualSingleCutComponentEquiv_stabilizer]
      exact hl' d
    · intro d
      rw [←actualSingleCutComponentEquiv_stabilizer]
      exact hr' d
  obtain ⟨d,hd,hn⟩ := hn
  obtain ⟨F,hF,hAct⟩ := u.property.marking
  exfalso
  apply no_interchange A B ha hb (f₀) hf F hF hAct d hd hn
  rw [←actualSingleCutComponentEquiv_stabilizer,← h]
  exact (hl' d).mpr hd

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
