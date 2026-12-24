import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskStabilizers
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceTupleGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides

/-! Use the true marked geodesic and its two oriented nonabelian shores. -/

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
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods Physical Physical.Origin Reflection
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {g : ℕ} {P : PeripheralSystem R.val n} (D : ReferencePants R P g)
    (j : Fin (WP.dimension g n)) (u : BorderedWP.MarkedRepresentation P 0)
local notation "a₀" => D.axis j
local notation "s₀" => D.sides j
local notation "Γ" => BorderedWP.markedImage u
local notation "f₀" => markedReferenceDeckEquiv u
local notation "R₁" =>
  (Subtype.mk Γ (FN.Admissible.cofinite (Subtype.property (completeMarking u)))
    : CofiniteSurfaceGroup)
local notation "P₁" => WPSource.markedImagePeripheral (completeMarking u)
local notation "p₁" => referenceProjection (R₁)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

theorem physical_axis :
    ∃ (b : PSLAxis Γ) (B : CutSides b),
      b.deck = f₀ (a₀).deck ∧ b.period = physicalLength (u.val.hom (a₀).deck) ∧
      (∀ d, f₀ d ∈ componentStabilizer b B.left ↔ d ∈ componentStabilizer (a₀) (s₀).left) ∧
      (∀ d, f₀ d ∈ componentStabilizer b B.right ↔ d ∈ componentStabilizer (a₀) (s₀).right) ∧
      ∀ C ∈ ({B.left,B.right} : Set (CutComponent b)),
        ∃ w ∈ componentStabilizer b C, ¬ Commute b.deck w := by
  let L := classicalLift (Deck Γ) (And.right (Subtype.property Γ))
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  let : DiscreteTopology L.group := discreteLinear Γ
  let : IsCancelSMul L.group ℍ := freeLinear Γ
  obtain ⟨b,hb,hf⟩ := actual_marked_simple_cut_of_original_reference u (L₀) L D.axis
    ⟨D.simple,D.disjoint⟩
  obtain ⟨B⟩ := actual_simple_psl_cuff_sides Γ (b j) (hb.1 j)
  obtain ⟨v,w,hv,hw,hv',hw',_⟩ := GoldmanTwins.words D j
  obtain ⟨hl,hr⟩ :=
    marked_stabilizers u (s₀) B (D.simple j) (hb.1 j) (hf j) ⟨v,hv,hv'⟩
  have he : (b j).period = physicalLength ((b j).deck : PSL2) :=
    psl_period_eq_translationLength _ _ (b j).isometry _ (b j).period_pos (b j).translates
  rw [hf] at he
  refine ⟨b j,B,hf j,he,hl,hr,?_⟩
  have hnc (c : Word) (hc : ¬ Commute (a₀).deck c) : ¬ Commute (b j).deck (f₀ c) := by
    rw [hf]
    intro h
    exact hc ((f₀).injective (by rw [map_mul,map_mul,h.eq]))
  rintro C (rfl|hc)
  · exact ⟨f₀ v,(hl v).mpr hv,hnc v hv'⟩
  rw [mem_singleton_iff] at hc
  exact ⟨f₀ w,hc.symm ▸ (hr w).mpr hw,hnc w hw'⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
