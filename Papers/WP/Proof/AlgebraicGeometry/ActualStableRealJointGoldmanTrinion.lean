import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedAnchoredCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuspLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffMarking

/-! Free waist generator and both true peripheral words in a two-cusp trinion. -/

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
variable {S : Fixed} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : Full S)
namespace Full
open Trinion WP.V5.Local.Statements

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
open FreeGroup (of)
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

theorem anchored_waist (c : Fin (Q).components)
    (q : Fin (pantsDimension S.g S.n) × Fin 2)
    (hq : (Q).edgeVertex q = c) (hu : ∀ t, (Q).edgeVertex t = c → t = q) :
    ∃ B : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis (Full.anchor l K c),
      pslConjugateOrInverse (K.axis q.1).deck (B (of false)).val ∧
      Peripheral S.P (B (of true)).val ∧ Peripheral S.P (B (of false * of true)).val := by
  obtain ⟨M⟩ := frame
  let t : (Q).Boundary c := .inr ⟨q, hq⟩
  let u := Fintype.equivFin ((Q).Boundary c)
  have hn : (Q).boundaryCount c = Trinion.model.n := (K.trivalent l c).2
  let f := Fin.castOrderIso hn
  let e := f.toEquiv.trans (Equiv.swap (f (u t)) M.y)
  have hy : e (u t) = M.y := Equiv.swap_apply_left _ _
  obtain ⟨N⟩ := child_marking S.Source l κ hi hs hd hf S.P c Trinion.model
    (K.trivalent l c).1 e
  let U := N.equivalence.trans (Full.anchorDeck l K c)
  have eq := @pslConjugateOrInverse_equivalence Γ
  have hother {i : Fin 3} {x : Deck Trinion.model.Source.val} (hi' : i ≠ M.y)
      (hx : pslConjugateOrInverse (Trinion.model.P.generator i) x) :
      Peripheral S.P (U x).val := by
    obtain ⟨s, h⟩ := (u.trans e).surjective i
    change e (u s) = i at h
    rcases s with b | b
    · refine ⟨b.val, eq.trans ?_ (signs_map (S := S) U hx)⟩
      rw [← h]
      dsimp only [U, MulEquiv.trans_apply]
      rw [Full.anchorDeck_val]
      exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
        c e Trinion.model.P N b
    have he : (Sum.inr b : (Q).Boundary c) = t := congrArg Sum.inr (Subtype.ext
      (hu b.val b.property))
    exact (hi' (h.symm.trans ((congrArg (e ∘ u) he).trans hy))).elim
  refine ⟨M.B.trans U, eq.trans ?_ (signs_map (S := S) U M.second),
    hother M.xy M.first, hother M.yz.symm M.third⟩
  rw [← hy]
  dsimp only [U, MulEquiv.trans_apply]
  rw [Full.anchorDeck_val]
  have he : pslConjugateOrInverse (K.axis q.1).deck (a q.1).deck :=
    (referenceWordClass_eq_iff _ _).mp
      (original_referenceWordClass_native_axis Γ l (K.axis q.1)).symm
  exact eq.trans he (original_reference_marked_chamber_boundary_word_reindex S.Source l
    κ hi hs hd hf S.P c e Trinion.model.P N ⟨q, hq⟩)

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
