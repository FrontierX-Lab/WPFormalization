import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAnchor

/-! Each of the three ordered meridians is realized by an actual marked chamber inclusion. -/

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
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (K : NeckCut S r w)
namespace Trinion

local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl

theorem anchor_words (i : Fin S.n) (Z : Fixed)
    (e : Fin ((Q).boundaryCount ((Q).cuspVertex i)) ≃ Fin Z.n)
    (M : ChildMarking S.Source l κ hi hs hd hf S.P ((Q).cuspVertex i) Z e)
    (t : (Q).Boundary ((Q).cuspVertex i)) :
    let c := (Q).cuspVertex i
    let U := M.equivalence.trans (anchorDeck l K c)
    pslConjugateOrInverse (meridian K (Q) i t)
      (U (Z.P.generator (e ((Fintype.equivFin ((Q).Boundary c)) t)))).val := by
  intro c U
  dsimp only [U,MulEquiv.trans_apply]
  rw [anchorDeck_val]
  rcases t with b|b
  · exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
      c e Z.P M b
  have he : pslConjugateOrInverse (K.axis b.val.1).deck (a b.val.1).deck :=
    (referenceWordClass_eq_iff _ _).mp
      (original_referenceWordClass_native_axis Γ l (K.axis b.val.1)).symm
  exact (@pslConjugateOrInverse_equivalence Γ).trans he
    (original_reference_marked_chamber_boundary_word_reindex S.Source l κ hi hs hd hf S.P
      c e Z.P M b)

theorem anchor_plant (i : Fin S.n) (T : Three K (K.data l) i) :
    Nonempty (Planted K) := by
  obtain ⟨M⟩ := frame
  let c := (Q).cuspVertex i
  let u := Fintype.equivFin ((Q).Boundary c)
  let e : Fin ((Q).boundaryCount c) ≃ Fin model.n := u.symm.trans (T.order M)
  obtain ⟨N⟩ := child_marking S.Source l κ hi hs hd hf S.P c model T.genus e
  apply T.planted M (N.equivalence.trans (anchorDeck l K c))
  intro t
  have h : e (u t) = T.order M t := congrArg (T.order M) (u.symm_apply_apply t)
  rw [← h]
  exact anchor_words l K i model e N t

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
