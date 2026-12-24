import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTrinionOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrbitGraph

/-! In both physical families the ordered cut graph classifies the based gap orbit. -/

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

def SameGraph (K : NeckCut S r w) (K' : NeckCut S r w') : Prop :=
  Nonempty (K.extend.D.Isomorphism K'.extend.D)

theorem edge_class (e t : (D).Edge)
    {K : NeckCut S 1 ((D).edgeCode e)} {K' : NeckCut S 1 ((D).edgeCode t)}
    (P : Face K) (Q : Face K') (hj : (D).destination e = (D).destination t) :
    SameGraph K K' ↔ ∃ u : S.G, u • (D).edgeCode e = (D).edgeCode t := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  constructor
  · rintro ⟨c⟩
    have h := second_label hS hd i σ e K
    rw [hj] at h
    exact outer_orbit P Q (root_edges hS hd i σ e t K K') _ h
      (second_label hS hd i σ t K') l c
  rintro ⟨u,he⟩
  exact orbit_graph (K := K) (K' := K') l u he

theorem bend_class (e t : (D).Bend)
    {K : NeckCut S 2 ((D).bendCode e)} {K' : NeckCut S 2 ((D).bendCode t)}
    (P : Face K) (Q : Face K') :
    SameGraph K K' ↔ ∃ u : S.G, u • (D).bendCode e = (D).bendCode t := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  constructor
  · rintro ⟨c⟩
    exact inner_orbit P Q (root_bends hS hd i σ e t K K') l c
  rintro ⟨u,he⟩
  exact orbit_graph (K := K) (K' := K') l u he

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
