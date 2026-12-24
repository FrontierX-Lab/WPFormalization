import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalDestination

/-! Every non-root boundary contributes a nonempty, invariant part of the edge set. -/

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

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P)

theorem edge_destination (e : D.Edge) :
    ∃ a b, BasedPair.label a b = D.edgeCode e ∧
      OrderTrace.returns (P.generator (D.destination e)) b := by
  obtain ⟨a,b,h,_,hb⟩ := (D.signed_edge e).choose_spec.1
  have hJ := runs_root ρ l D.base D.interior (D.destination e) (hL _)
  obtain ⟨d,hd⟩ := D.cuff e.val.val.val
  exact ⟨a,b,h,(incoming_iff ρ l hL D.base D.interior (run_label ρ l _ _ hJ)
    hJ (negative_runs _ _ _ hb)).mp ⟨d,hd.symm⟩⟩

theorem edge_destination_mark (e f : D.Edge) (u : MappingClass P M)
    (hu : u • D.edgeCode e = D.edgeCode f) : D.destination e = D.destination f := by
  obtain ⟨φ,rfl,_⟩ := marked_root M i u
  obtain ⟨a,b,h,hb⟩ := D.edge_destination e
  obtain ⟨c,d,h',hd⟩ := D.edge_destination f
  rw [← h,← h',smul_label] at hu
  obtain ⟨v,_,hv⟩ := label_eq.mp hu
  rw [hv] at hd
  exact returns_unique (returns_conj (returns_mark M φ hb) v) hd

theorem edge_exists (j : Fin n) (hj : j ≠ i) :
    ∃ e : D.Edge, D.destination e = j := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hn : ¬incoming hG W (cuffWall ρ j (hL j)) :=
    fun h => hj (cuff_unique ρ l hL h).symm
  obtain ⟨u,hu⟩ := reaches_component hG D.base D.interior W (coreDomain_closed _)
    (coreDomain_convex _) (actual_boundary ρ) (actual_period ρ l D.base D.interior i (hL i)) hn
  obtain ⟨r,d,_,hd⟩ := D.present hu
  have he : ¬incoming hG W r.val.val := by
    rw [← hd,move_incoming,move_incoming]
    exact hn
  obtain ⟨v,hv⟩ := D.cuff r.val.val
  refine ⟨⟨r,he⟩,cuff_unique ρ l hL ⟨(δ d * u)⁻¹ * v,?_⟩⟩
  change move hG _ (cuffWall ρ (D.label r.val.val) _) = _
  rw [← move_mul] at hd
  rw [move_mul,← hv,← hd,move_inv]
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
