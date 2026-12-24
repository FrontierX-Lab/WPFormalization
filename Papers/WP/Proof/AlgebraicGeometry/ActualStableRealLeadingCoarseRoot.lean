import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingThreeEnds

/-! On the simple cut itself, both meridians fix the same root chamber. -/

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

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

def Based (K : NeckCut S r w) : Prop :=
  ∃ v : Vertex Γ K.axis, K.a • v = v ∧ K.b • v = v

theorem based_at (K : NeckCut S r w)
    (h : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : IsParabolicPSL (K.b : PSL2) ∨ 1 < r) (hr : 0 < r) : Based K := by
  have hc (e : Fin r) : Controlled (S := S) K.axis
      (if 1 < r ∧ e.val = 0 then K.b else K.b * K.a) := Or.inr ⟨e,K.neck e⟩
  apply common K.simple (Or.inl (cusp K.a ⟨i,h⟩))
  · rcases hb with h'|h'
    · exact Or.inl h'
    simpa [h'] using hc ⟨0,hr⟩
  by_cases h' : 1 < r
  · simpa using hc ⟨1,h'⟩
  simpa [h'] using hc ⟨0,hr⟩

theorem Based.half (h : Based K) (hp : pslConjugateOrInverse (S.P.generator i) K.a)
    (e : Fin r) : ∃ s, K.extend.D.edgeVertex (e,s) = K.extend.D.cuspVertex i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨v,ha,hb⟩ := h
  obtain ⟨s,hs⟩ := K.incident_both l v ha hb e
  exact ⟨s,hs.trans (K.locate_peripheral l i v K.a hp ha)⟩

theorem Based.second (h : Based K) (hp : pslConjugateOrInverse (S.P.generator i) K.a)
    {j : Fin S.n} (hq : pslConjugateOrInverse (S.P.generator j) K.b) :
    K.extend.D.cuspVertex j = K.extend.D.cuspVertex i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨v,ha,hb⟩ := h
  exact (K.locate_peripheral l j v K.b hq hb).symm.trans (K.locate_peripheral l i v K.a hp ha)

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
