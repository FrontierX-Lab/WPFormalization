import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSignedWord

/-! Realize both kinds of actual marked gaps by oriented pairs of deck elements. -/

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
open WP.V5.GenuineChildCut


open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)


def ExitTrace (e : D.Edge) (p : V) : Prop :=
  (∃ a b, BasedPair.label a b = p ∧ axisSet (ρ.val.hom a) = (W).val ∧
    axisSet (ρ.val.hom b) = e.val.val.val.val) ∧ lengths ρ p = (L (D.destination e), D.waist e)

def BendTrace (e : D.Bend) (p : V) : Prop :=
  (∃ a b, BasedPair.label a b = p ∧ axisSet (ρ.val.hom a) = (W).val ∧
    move hG (δ b) W = e.val.val.val) ∧ lengths ρ p = D.pair e

theorem exit_trace (e : D.Edge) : ∃ p, D.ExitTrace e p := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨u, _, hu⟩ := shift_fix hG D.base D.interior W hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  obtain ⟨g, _, hg, hv⟩ := frame_period hG D.base D.interior W
    (D.scheme.signed e) (D.label_period e.val.val.val)
  refine ⟨BasedPair.label ((δ).symm u) ((δ).symm g), ⟨_, _, rfl,
    wall_axis ρ l _ _ _ (hL i) hu, wall_axis ρ l _ _ _ (hL _) hv⟩, ?_⟩
  rw [adjacent_word ρ l hL D.base D.interior W (D.scheme.external e).signs hg hu]
  exact Prod.ext (peripheral_length (D.scheme.P e) (hL (D.destination e))) rfl

theorem bend_trace (e : D.Bend) : ∃ p, D.BendTrace e p := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨u, _, hu⟩ := shift_fix hG D.base D.interior W hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  obtain ⟨ha, g, he, hg⟩ := D.scheme.internal e
  refine ⟨BasedPair.label ((δ).symm u) ((δ).symm g), ⟨_, _, rfl, wall_axis ρ l _ _ _ (hL i) hu, ?_⟩,
    adjacent_word ρ l hL _ _ _ ha.signs hg hu⟩
  rw [(δ).apply_symm_apply]
  exact he

def edgeWord (e : D.Edge) : V := (D.exit_trace e).choose

def bendWord (e : D.Bend) : V := (D.bend_trace e).choose

end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
