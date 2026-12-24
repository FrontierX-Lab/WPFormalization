import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitTransport

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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


/-- The chosen labels and the simple neck on the unfilled reference. -/
structure Ends (S : Fixed) (i j : Fin S.n) (w : S.Words) : Prop where
  ne : j ≠ i
  realized : Nonempty (NeckCut S 1 w)
  root : ∀ U : NeckCut S 1 w, pslConjugateOrInverse (S.P.generator i) U.a
  other : ∀ U : NeckCut S 1 w, pslConjugateOrInverse (S.P.generator j) U.b

theorem choose_ends (hd : 0 < pantsDimension S.g S.n) (i j : Fin S.n) (hj : j ≠ i) :
    ∃ w : S.Words, Ends S i j w := by
  let A : Fixed := { S with L := fun _ => 1, hp := fun _ => zero_le_one }
  have hA : ∀ t, 0 < A.L t := fun _ => zero_lt_one
  obtain ⟨σ,_⟩ := Quot.exists_rep (A.atlas.centre 0)
  let D := census hA hd i σ
  obtain ⟨e,he⟩ := D.edge_exists j hj
  obtain ⟨T⟩ := edge_cut hA hd i σ e
  refine ⟨D.edgeCode e,hj,⟨⟨T.a,T.b,T.names,T.axis,T.simple,T.neck⟩⟩,?_,?_⟩
  · intro U
    exact edge_root hA hd i σ e ⟨U.a,U.b,U.names,U.axis,U.simple,U.neck⟩
  intro U
  rw [← he]
  exact second_label hA hd i σ e ⟨U.a,U.b,U.names,U.axis,U.simple,U.neck⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
