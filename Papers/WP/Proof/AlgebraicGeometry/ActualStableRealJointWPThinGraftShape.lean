import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftOrder

/-! All retained label multisets are independent of the child enumeration. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

open WP WP.V5.CutComponentFamily WP.V5.Local.CutTree

variable {S : Fixed} {D : MulticurveCutData S.n 1}
    (st : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths 1)
    (P Q : Enumeration D 1)

def node {n : ℕ} {d : MulticurveCutData n 1} (E : Enumeration d 1) :=
  E.index (E.root.succAbove 0)

theorem node_eq (hr : P.index P.root = Q.index Q.root) : node P = node Q := by
  let a := Q.index.symm (node P)
  have hn : a ≠ Q.root := by
    intro h
    have he : node P = P.index P.root := by rw [hr,← h]; exact (Q.index.apply_symm_apply _).symm
    exact Fin.succAbove_ne _ _ (P.index.injective he)
  obtain h|⟨k,h⟩ := Fin.eq_self_or_eq_succAbove Q.root a
  · exact (hn h).elim
  have he : a = Q.root.succAbove 0 := h.trans (congrArg _ (Subsingleton.elim k _))
  exact (Q.index.apply_symm_apply _).symm.trans (congrArg Q.index he)

local notation "child" K:max => (((K).residual st S.L S.hp x).kids 0)

theorem same_kid (hr : P.index P.root = Q.index Q.root) :
    (child P).g = (child Q).g ∧
      (List.ofFn (child P).L).Perm (List.ofFn (child Q).L) := by
  have he := node_eq (S := S) P Q hr
  constructor
  · exact congrArg D.genus he
  let l := fun c => inherited D c S.L x.val
  have hz (c) (p : Equiv.Perm (Fin (D.boundaryCount c))) :=
    p.ofFn_comp_perm (l c)
  refine (hz (node P) (P.perm (node P)).symm).trans ?_
  rw [he]
  exact (hz (node Q) (Q.perm (node Q)).symm).symm

end Graft

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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
namespace Graft


open scoped ENNReal

variable {S : Fixed} {w : S.Words} (K : NeckCut S 1 w)
open MeasureTheory Filter
local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
attribute [local instance] disc free


variable (P : Enumeration K.extend.D 1) {i j : Fin S.n} {T : List ℝ}
local notation "kid" x:max => (P.residual (K.stable ℓ) S.L S.hp x).kids 0

theorem shape (h : Ends S i j w) (hc : P.index P.root = K.extend.D.cuspVertex i)
    (hp : (List.ofFn S.L).Perm (0 :: 0 :: T)) (hi : S.L i = 0) (hj : S.L j = 0)
    (x : PositiveLengths 1) :
    (kid x).g = S.g ∧ (List.ofFn (kid x).L).Perm (x.val 0 :: T) := by
  obtain ⟨B,hB⟩ := boundary hp hi hj h.ne
  have h' : Ends S i (B.get (Sweep.slot T)).val w := by rwa [hB]
  obtain ⟨Q,hQ⟩ := h'.schedule B (Sweep.slot T) K
  have he := same_kid (S := S) (K.stable ℓ) x P Q (hc.trans hQ.root.symm)
  have hy := congrArg Description.children (hQ.lengths (K.stable ℓ) x)
  let Z := (Q.residual (K.stable ℓ) S.L S.hp x).kids 0
  change [(S.g,x.val 0 :: T)] =
    List.ofFn (fun d => (((Q.residual (K.stable ℓ) S.L S.hp x).kids d).g,
      List.ofFn ((Q.residual (K.stable ℓ) S.L S.hp x).kids d).L)) at hy
  rw [List.ofFn_succ,List.ofFn_zero] at hy
  have hu : (S.g,x.val 0 :: T) = (Z.g,List.ofFn Z.L) := (List.cons.inj hy).1
  exact ⟨he.1.trans (congrArg Prod.fst hu.symm),
    he.2.trans (List.Perm.of_eq (congrArg Prod.snd hu.symm))⟩

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
