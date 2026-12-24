import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFirstLabel

/-! Three distinct contacts determine the graph with no self-loop assumption. -/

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

namespace Chamber

variable (P : Chamber K) {i : Fin S.n}

def Small (K : NeckCut S r w) (i : Fin S.n) :=
  2 * K.extend.D.genus (K.extend.D.cuspVertex i) +
    K.extend.D.boundaryCount (K.extend.D.cuspVertex i) ≤ 3

include P in
def face {b : ℕ} {old : Fin b → Fin S.n} (C : Star.Contacts K.extend.D i old) : Face K := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact ⟨P.v,P.basis,P.root,P.other,K.no_loop l (K.star C) P.v⟩

include P in
theorem incident (h : pslConjugateOrInverse (S.P.generator i) K.a)
    (e : Fin r) : ∃ s, K.extend.D.edgeVertex (e,s) = K.extend.D.cuspVertex i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨s,hs⟩ := K.incident_both l P.v P.fixed_a P.fixed_b e
  exact ⟨s,hs.trans (K.locate_peripheral l i P.v K.a h P.fixed_a)⟩

include P in
theorem old (h : pslConjugateOrInverse (S.P.generator i) K.a)
    {j : Fin S.n} (h' : pslConjugateOrInverse (S.P.generator j) K.b) :
    K.extend.D.cuspVertex j = K.extend.D.cuspVertex i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact (K.locate_peripheral l j P.v K.b h' P.fixed_b).symm.trans
    (K.locate_peripheral l i P.v K.a h P.fixed_a)

end Chamber
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
