import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindGraph

/-! Read two ordered interior waists against the peripheral generator of the root. -/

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
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β

theorem ordered_generators {i : Fin S.n} (T : Star S.g i (K.data l))
    (hn : (K.data l).boundaryCount ((K.data l).cuspVertex i) = 3) :
    ∃ a b : Deck Γ, pslConjugateOrInverse (S.P.generator i) a ∧
      pslConjugateOrInverse (K.axis 0).deck b ∧
      pslConjugateOrInverse (K.axis 1).deck (b * a) := by
  obtain ⟨M⟩ := frame
  let c := (Q).cuspVertex i
  let X := (Q).Boundary c
  let x : X := .inl ⟨i,rfl⟩
  let y : X := .inr ⟨(0,T.side 0),T.near 0⟩
  let z : X := .inr ⟨(1,T.side 1),T.near 1⟩
  have hyz : y ≠ z := fun h => zero_ne_one (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj h))).1
  let v := triple x y z (by simp [x,y]) (by simp [x,z]) hyz hn
  let m := triple M.x M.y M.z M.xy M.xz M.yz (Fintype.card_fin 3)
  let u := Fintype.equivFin X
  let e : Fin ((Q).boundaryCount c) ≃ Fin model.n := u.symm.trans (v.symm.trans m)
  obtain ⟨N⟩ := child_marking S.Source l κ hi hs hd hf S.P c model T.zero e
  let U := N.equivalence.trans (anchorDeck l K c)
  have hv (j : Fin 3) : pslConjugateOrInverse (meridian K (Q) i (v j))
      (U (model.P.generator (m j))).val := by
    have h : e (u (v j)) = m j := by
      exact congrArg m ((congrArg v.symm (u.symm_apply_apply (v j))).trans
        (v.symm_apply_apply j))
    rw [← h]
    exact anchor_words l K i model e N (v j)
  let eq := @pslConjugateOrInverse_equivalence Γ
  refine ⟨(U (M.B (FreeGroup.of true))).val,(U (M.B (FreeGroup.of false))).val,
    eq.trans (hv 0) (signs_map (S := S) U M.first),
    eq.trans (hv 1) (signs_map (S := S) U M.second),?_⟩
  have h := eq.trans (hv 2) (signs_map (S := S) U M.third)
  rw [map_mul,map_mul] at h
  exact h

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
