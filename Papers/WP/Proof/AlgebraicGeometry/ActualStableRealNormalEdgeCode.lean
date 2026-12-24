import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairInjective
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSignedTransport

/-! Canonical oriented edge pairs in the original deck group. -/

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



open OrderTrace

def SignedEdge (e : D.Edge) (p : V) : Prop :=
  (∃ a b, BasedPair.label a b = p ∧ Negative D.base D.interior W (δ a) ∧
    Negative D.base D.interior e.val.val.val (δ b)) ∧
      lengths ρ p = (L (D.destination e), D.waist e)

theorem signed_edge (e : D.Edge) : ∃ p, D.SignedEdge e p := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨u, _, hu⟩ := shift_fix hG D.base D.interior W hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  obtain ⟨g, _, hg, hv⟩ := frame_period hG D.base D.interior W
    (D.scheme.signed e) (D.label_period e.val.val.val)
  refine ⟨BasedPair.label ((δ).symm u) ((δ).symm g), ⟨_, _, rfl, ?_, ?_⟩, ?_⟩
  · rw [MulEquiv.apply_symm_apply]
    exact ⟨_,hx,hu⟩
  · rw [MulEquiv.apply_symm_apply]
    exact ⟨_,D.label_period e.val.val.val,hv⟩
  rw [adjacent_word ρ l hL D.base D.interior W (D.scheme.external e).signs hg hu]
  exact Prod.ext (peripheral_length (D.scheme.P e) (hL (D.destination e))) rfl

def edgeCode (e : D.Edge) := (D.signed_edge e).choose

theorem edge_axis (e : D.Edge) : D.ExitTrace e (D.edgeCode e) := by
  obtain ⟨⟨a,b,h,h₁,h₂⟩,he⟩ := (D.signed_edge e).choose_spec
  exact ⟨⟨a,b,h,axis_runs ρ l _ _ (negative_runs _ _ _ h₁),
    axis_runs ρ l _ _ (negative_runs _ _ _ h₂)⟩, he⟩

theorem edgeCode_injective : Function.Injective D.edgeCode := by
  intro e f hef
  obtain ⟨⟨a,b,h,h₁,h₂⟩,_⟩ := D.edge_axis e
  obtain ⟨⟨a',b',h',h₁',h₂'⟩,_⟩ := D.edge_axis f
  obtain ⟨d,ha,hb⟩ := label_eq.mp (h.trans (hef.trans h'.symm))
  apply Subtype.ext
  exact D.normalize (wall_translate ρ l h₁ h₁' ha) (wall_translate ρ l h₂ h₂' hb)

theorem negative_eq {A : BoundaryWall C} {a b : Deck R.val}
    (ha : Negative D.base D.interior A (δ a)) (hb : Negative D.base D.interior A (δ b)) :
    a = b := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  exact (δ).injective (negative_unique ha hb)

theorem edgeCode_eq (e : D.Edge) {a b : Deck R.val}
    (ha : Negative D.base D.interior W (δ a))
    (hb : Negative D.base D.interior e.val.val.val (δ b)) :
    D.edgeCode e = BasedPair.label a b := by
  obtain ⟨u,v,h,h₁,h₂⟩ := (D.signed_edge e).choose_spec.1
  rw [D.negative_eq h₁ ha, D.negative_eq h₂ hb] at h
  exact h.symm
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
