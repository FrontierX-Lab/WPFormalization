import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTurnBasis

/-! Use signed peripheral comparison on the aligned auxiliary basis. -/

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

namespace Planted

variable (P : Planted K)

abbrev root := (P.B (of true)).val

abbrev secondWord := (P.B (of false)).val

theorem both : pslConjugateOrInverse (K.b * K.a) (P.secondWord * P.root) := by
  simpa only [map_mul,Subgroup.coe_mul] using P.third

def aux : NeckCut S r (label P.root P.secondWord) where
  a := P.root
  b := P.secondWord
  names := rfl
  axis := K.axis
  simple := K.simple
  neck e := by
    have eq := @pslConjugateOrInverse_equivalence Γ
    have h := K.neck e
    split at h <;> rename_i ht
    · rw [ite_eq_left ht]
      exact eq.trans (eq.symm P.second) h
    rw [ite_eq_right ht]
    exact eq.trans (eq.symm P.both) h

def face (C : Star S.g i K.extend.D) : Face P.aux := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact ⟨P.v,P.B,rfl,rfl,K.no_loop l C P.v⟩

theorem label_basis (h : label P.root P.secondWord = w) : Nonempty (Chamber K) := by
  obtain ⟨d,hd,he⟩ := label_eq.mp (h.trans K.names.symm)
  let J : CutTree.componentStabilizer Γ K.axis P.v ≃*
      CutTree.componentStabilizer Γ K.axis (d • P.v) :=
    MulAction.stabilizerEquivStabilizer (g := d) (a := P.v) (show d • P.v = d • P.v from rfl)
  exact ⟨⟨d • P.v,P.B.trans J,hd.symm,he.symm⟩⟩

end Planted
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
