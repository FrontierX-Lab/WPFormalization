import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOrientedPair

/-! Pick the two waist lifts on a genuine one-hole torus chamber. -/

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

theorem anchored_loop (c : Fin (Q).components)
    (i : Fin S.n) (e₀ : Fin (pantsDimension S.g S.n)) (hn : S.n = 1)
    (hw : pantsDimension S.g S.n = 1) (hi' : (Q).cuspVertex i = c) :
    ∃ B : FreeGroup Bool ≃* CutTree.componentStabilizer Γ K.axis (Full.anchor l K c),
      Peripheral S.P (B (of true)).val ∧
      pslConjugateOrInverse (K.axis e₀).deck (B (of false)).val ∧
      pslConjugateOrInverse (K.axis e₀).deck (B (of false * of true)).val := by
  obtain ⟨M⟩ := frame
  let t : (Q).Boundary c := .inl ⟨i, hi'⟩
  let u := Fintype.equivFin ((Q).Boundary c)
  have h₀ : (Q).boundaryCount c = Trinion.model.n := (K.trivalent l c).2
  let f := Fin.castOrderIso h₀
  let e := f.toEquiv.trans (Equiv.swap (f (u t)) M.x)
  have hx : e (u t) = M.x := Equiv.swap_apply_left _ _
  obtain ⟨N⟩ := child_marking S.Source l κ hi hs hd hf S.P c Trinion.model
    (K.trivalent l c).1 e
  let U := N.equivalence.trans (Full.anchorDeck l K c)
  have eq := @pslConjugateOrInverse_equivalence Γ
  have hother {k : Fin 3} {x : Deck Trinion.model.Source.val} (hk : k ≠ M.x)
      (hx' : pslConjugateOrInverse (Trinion.model.P.generator k) x) :
      pslConjugateOrInverse (K.axis e₀).deck (U x).val := by
    obtain ⟨s, h⟩ := (u.trans e).surjective k
    change e (u s) = k at h
    rcases s with b | b
    · have he : (Sum.inl b : (Q).Boundary c) = t :=
        congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
      exact (hk (h.symm.trans ((congrArg (e ∘ u) he).trans hx))).elim
    apply eq.trans _ (signs_map (S := S) U hx')
    rw [← h]
    dsimp only [U, MulEquiv.trans_apply]
    rw [Full.anchorDeck_val]
    have he : pslConjugateOrInverse (K.axis b.val.1).deck (a b.val.1).deck :=
      (referenceWordClass_eq_iff _ _).mp
        (original_referenceWordClass_native_axis Γ l (K.axis b.val.1)).symm
    rw [show e₀ = b.val.1 from Fin.ext (by omega)]
    exact eq.trans he (original_reference_marked_chamber_boundary_word_reindex S.Source l
      κ hi hs hd hf S.P c e Trinion.model.P N b)
  refine ⟨M.B.trans U, ⟨i, eq.trans ?_ (signs_map (S := S) U M.first)⟩,
    hother M.xy.symm M.second, hother M.xz.symm M.third⟩
  rw [← hx]
  dsimp only [U, MulEquiv.trans_apply]
  rw [Full.anchorDeck_val]
  exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
    c e Trinion.model.P N ⟨i, hi'⟩

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
