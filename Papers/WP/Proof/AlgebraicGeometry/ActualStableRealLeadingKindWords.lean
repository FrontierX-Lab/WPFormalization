import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindTransfer

/-! Produce a peripheral and two interior words for every stable ordered return. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : NeckCut S 2 w)
namespace Trinion

local notation "Γ" => S.Source.val

theorem kind_words (hg : 2 ≤ S.g) {i : Fin S.n} {L : List ℝ} (B : BoundaryList S i L)
    (k : Kind S.g L) (hk : ¬ vacant (kindData S.g L k)) :
    ∃ (w : S.Words) (K : NeckCut S 2 w) (T : Star S.g i K.extend.D),
      T.profile B = k ∧ pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨D,T,st,hn,rfl⟩ := kind_graph hg B k hk
  let l₀ := classicalLift (Deck Γ) S.Source.val.property.2
  let _ : DiscreteTopology l₀.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l₀.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  obtain ⟨A,hA,⟨φ⟩⟩ := Sewn.realize l₀ (actualWPPants S.g S.n S.hs) D st T.connected T.euler
  obtain ⟨w₀,K₀,h⟩ := cut_of_axes (S := S) A hA
  subst A
  change (K₀.data l₀).Isomorphism D at φ
  let U := pull_star l₀ K₀ T φ
  have hc : (K₀.data l₀).boundaryCount ((K₀.data l₀).cuspVertex i) = 3 := by
    rw [φ.boundaryCount_eq,φ.cusp_eq,hn]
  obtain ⟨a,b,ha,hb,hc'⟩ := ordered_generators l₀ K₀ U hc
  let K' : NeckCut S 2 (label a b) :=
    { a := a
      b := b
      names := rfl
      axis := K₀.axis
      simple := K₀.simple
      neck := by
        intro e
        fin_cases e
        · exact pslConjugateOrInverse_equivalence.symm hb
        exact pslConjugateOrInverse_equivalence.symm hc' }
  refine ⟨_,K',U,?_,ha⟩
  exact U.iso_profile B T φ

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
