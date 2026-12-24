import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWaistSigns

/-! The oriented pair of a positive bend is determined up to reversal by its free waist. -/

noncomputable section
set_option autoImplicit false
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

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable {K : NeckCut S 1 w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements



variable {v : Vertex S.Source.val K.axis}
    (B : FreeGroup Bool ≃* CutTree.componentStabilizer S.Source.val K.axis v)


theorem innerPair {x y : FreeGroup Bool} (hx : IsConj (of true) x)
    (hy : signClass (of false) y) (hz : signClass (of false * of true) (y * x)) :
    label (B x).val (B y).val = label (B (of true)).val (B (of false)).val := by
  let f : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun b => if b then x else y
  have he : f (of true) = x := by simp [f]
  have hf : f (of false) = y := by simp [f]
  obtain ⟨d,hd⟩ := positive f (he.symm ▸ hx) (hf.symm ▸ hy) (by rw [map_mul,hf,he]; exact hz)
  rw [eq_comm,label_eq]
  refine ⟨(B d).val,?_,?_⟩
  · rw [← he,hd]
    simp [MulAut.conj_apply]
  rw [← hf,hd]
  simp [MulAut.conj_apply]

theorem localLabels {x y : FreeGroup Bool}
    (h : pslConjugateOrInverse (K.axis 0).deck (B (of false)).val)
    (hs : pslConjugateOrInverse (K.axis 0).deck (B (of false * of true)).val)
    (hx : IsConj (of true) x)
    (hy : pslConjugateOrInverse (K.axis 0).deck (B y).val)
    (hz : pslConjugateOrInverse (K.axis 0).deck (B (y * x)).val) :
    label (B x).val (B y).val = label (B (of true)).val (B (of false)).val ∨
      flipPair (label (B x).val (B y).val) = label (B (of true)).val (B (of false)).val := by
  rcases localWaist B h hs hy with hy'|hy'
  · exact Or.inl (innerPair B hx hy' ((localWaist B h hs hz).resolve_left
      (notSameSide hx hy')))
  have hz' := (localWaist B h hs hz).resolve_right (notSameSide hx hy')
  have hv : signClass (of false * of true) (y⁻¹ * x⁻¹ * x) := by
    rw [inv_mul_cancel_right]
    exact signInv hy'
  have he := innerPair B hx (switchSide hz') hv
  right
  simpa only [flip_pair,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using he


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
