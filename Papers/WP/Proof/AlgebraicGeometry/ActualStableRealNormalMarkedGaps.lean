import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalHolonomy

/-! Resolved positive marked gaps exist uniformly in every positive-dimensional FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)

structure MarkedGaps where
  base : ℍ
  interior : base ∈ interior C
  label : BoundaryWall C → Fin n
  cuff : ∀ j, ∃ a : l.group, j = move hG a (cuffWall ρ (label j) (hL (label j)))
  scheme : Resolution hG base interior (cuffWall ρ i (hL i)) (L i) (L ∘ label)

theorem marked_gaps {g : ℕ} {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D L) (hd : 0 < pantsDimension g n) :
    Nonempty (MarkedGaps ρ l hL i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨o, ho⟩ := ρ.property.core_interior_nonempty
  choose label _ b hb using cuff_exists ρ l o ho
  have hp (j : BoundaryWall C) : period o ho j l.group ((L ∘ label) j) := by
    have he := period_moved hG o ho _ (actual_period ρ l o ho (label j) (hL _)) (b j)
    rw [← hb j] at he
    exact he
  let W := cuffWall ρ i (hL i)
  have hx := actual_period ρ l o ho i (hL i)
  have hN := actual_nonpants ρ l F hL hd o ho W hx
  obtain ⟨d⟩ := resolve hG o ho W (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hx hN _ hp
  exact ⟨o, ho, label, fun j => ⟨b j, hb j⟩, d⟩

end WP.Geometry.HyperbolicGaps.Normal
