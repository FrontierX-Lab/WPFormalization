import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindMeridians

/-! Pull an ordered star back along a labelled cut isomorphism. -/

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

def pull_star {D : MulticurveCutData S.n 2} {i : Fin S.n} (T : Star S.g i D)
    (φ : (K.data l).Isomorphism D) : Star S.g i (K.data l) where
  side e := if φ.flip e then (T.side e).rev else T.side e
  near e := by
    apply φ.vertexEquiv.injective
    rw [φ.edge_eq,φ.cusp_eq]
    cases he : φ.flip e <;> simpa using T.near e
  outer e := by
    intro h
    have he := congrArg φ.vertexEquiv h
    rw [φ.edge_eq,φ.cusp_eq] at he
    apply T.outer e
    cases hf : φ.flip e <;> simpa [hf] using he
  zero := by rw [← φ.genus_eq,φ.cusp_eq,T.zero]
  connected := K.connected l
  euler := K.euler l

theorem cut_of_axes (A : Fin 2 → PSLAxis Γ) (hs : IsSimpleCut Γ A) :
    ∃ w : S.Words, ∃ K : NeckCut S 2 w, K.axis = A := by
  let b := (A 0).deck
  let a := b⁻¹ * (A 1).deck
  have h : b * a = (A 1).deck := mul_inv_cancel_left _ _
  refine ⟨label a b,⟨a,b,rfl,A,hs,?_⟩,rfl⟩
  intro e
  fin_cases e
  · exact pslConjugateOrInverse_equivalence.refl b
  change pslConjugateOrInverse (b * a) (A 1).deck
  rw [h]
  exact pslConjugateOrInverse_equivalence.refl _

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
