import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEdgeCode

/-! The canonical oriented edge image is a single fixed set for the whole FN chart. -/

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

local notation "Rep" => representatives hG D.base D.interior W (L i)

theorem present {B : BoundaryWall C} (h : active (event hG D.base D.interior W) B) :
    ∃ (e : Rep) (d : Deck R.val), move hG (δ d) W = W ∧ move hG (δ d) B = e.val.val := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨g,hg,s,hs,he⟩ := normalize_gap hG D.base D.interior W (coreDomain_closed _)
    (coreDomain_convex _) (actual_boundary ρ) (actual_period ρ l D.base D.interior i (hL i)) ⟨B,h⟩
  refine ⟨⟨_,he⟩, (δ).symm g, ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact ⟨hg,rfl⟩

theorem edge_mem {a b : Deck R.val} {B : BoundaryWall C}
    (ha : Negative D.base D.interior W (δ a)) (hb : Negative D.base D.interior B (δ b))
    (h : active (event hG D.base D.interior W) B) (hn : ¬incoming hG W B) :
    BasedPair.label a b ∈ range D.edgeCode := by
  obtain ⟨e,d,h₁,h₂⟩ := D.present h
  have h₃ : ¬incoming hG W e.val.val := by
    rw [← h₂,move_incoming]
    exact hn
  have hne : (W) ≠ B := awake.ne hG D.base D.interior W ⟨B,h⟩
  have ha' := negative_conj ρ l hL D.base D.interior hne.symm (negative_runs _ _ _ hb) ha d
  have hb' := negative_conj ρ l hL D.base D.interior hne (negative_runs _ _ _ ha) hb d
  rw [h₁] at ha'
  rw [h₂] at hb'
  refine ⟨⟨e,h₃⟩,?_⟩
  rw [D.edgeCode_eq ⟨e,h₃⟩ ha' hb']
  exact (label_eq.mpr ⟨d,rfl,rfl⟩).symm

variable {τ : BorderedWP.MarkedRepresentation P L}
    {m : SL2Lift (Deck (BorderedWP.markedImage τ))} (E : MarkedGaps τ m hL i)
    {g : ℕ} {J : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates J L)

include F in
theorem edge_transfer : range D.edgeCode ⊆ range E.edgeCode := by
  rintro _ ⟨e,rfl⟩
  obtain ⟨a,b,h,ha,hb⟩ := (D.signed_edge e).choose_spec.1
  obtain ⟨h₁,K,h₂,h₃,h₄⟩ := transport_edge ρ l hL i F D.base D.interior τ m E.base E.interior
    ha hb e.val.val.property e.property
  rw [← show BasedPair.label a b = D.edgeCode e from h]
  exact E.edge_mem h₁ h₂ h₃ h₄

include F in
theorem edge_stable : range D.edgeCode = range E.edgeCode :=
  Set.Subset.antisymm (D.edge_transfer E F) (E.edge_transfer D F)
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
