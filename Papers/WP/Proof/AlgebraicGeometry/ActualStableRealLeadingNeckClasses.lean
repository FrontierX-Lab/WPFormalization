import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAutomaticBasis

/-! The orbit types of simple ordered gap words are computed from the necks alone. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

def cutKind {L : List ℝ} (B : BoundaryList S i L) (e : (D).Bend)
    (K : NeckCut S 2 ((D).bendCode e)) : Kind S.g L :=
  (K.star (bend_contacts hS hd i σ e K)).profile B

theorem exit_iff (e t : (D).Edge)
    (K : NeckCut S 1 ((D).edgeCode e)) (U : NeckCut S 1 ((D).edgeCode t)) :
    (D).destination e = (D).destination t ↔
      ∃ u : S.G, u • (D).edgeCode e = (D).edgeCode t := by
  constructor
  · intro he
    obtain ⟨P⟩ := edge_basis hS hd i σ e K
    obtain ⟨Q⟩ := edge_basis hS hd i σ t U
    have hK := edge_contacts hS hd i σ e K
    have hU := edge_contacts hS hd i σ t U
    apply (edge_class hS hd i σ e t (P.face hK) (Q.face hU) he).mp
    exact Star.exterior_iso (K.star hK) (U.star hU)
      (fun j => by rw [hK.old_iff j,hU.old_iff j,he])
  rintro ⟨u,hu⟩
  exact (D).edge_destination_mark S.M e t u hu

theorem return_iff {L : List ℝ} (B : BoundaryList S i L) (e t : (D).Bend)
    (K : NeckCut S 2 ((D).bendCode e)) (U : NeckCut S 2 ((D).bendCode t)) :
    cutKind hS hd i σ B e K = cutKind hS hd i σ B t U ↔
      ∃ u : S.G, u • (D).bendCode e = (D).bendCode t := by
  obtain ⟨P⟩ := bend_basis hS hd i σ e K
  obtain ⟨Q⟩ := bend_basis hS hd i σ t U
  have hK := bend_contacts hS hd i σ e K
  have hU := bend_contacts hS hd i σ t U
  exact (Star.classes B (K.star hK) (U.star hU)
    (fun j => (hK.old_iff j).trans (hU.old_iff j).symm)).trans
      (bend_class hS hd i σ e t (P.face hK) (Q.face hU))

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
