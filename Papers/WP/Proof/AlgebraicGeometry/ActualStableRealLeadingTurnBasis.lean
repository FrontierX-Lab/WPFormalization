import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAnchorWords

/-! Reversing both free meridians preserves all three unoriented peripheral classes. -/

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

def turn : FreeGroup Bool ≃* FreeGroup Bool := by
  let f : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun x => (of x)⁻¹
  have he : f.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp [f]
  have h : Involutive f := DFunLike.congr_fun he
  exact MulEquiv.ofBijective f h.bijective

theorem turn_of (t : Bool) : turn (of t) = (of t)⁻¹ :=
  by simp [turn]

def reverse : Planted K where
  v := P.v
  B := turn.trans P.B
  first := by
    rw [MulEquiv.trans_apply,turn_of,map_inv]
    exact inverse_right P.first
  second := by
    rw [MulEquiv.trans_apply,turn_of,map_inv]
    exact inverse_right P.second
  third := by
    have h := inverse_right P.third
    rw [map_mul,Subgroup.coe_mul] at h
    rw [MulEquiv.trans_apply,map_mul,turn_of,turn_of,map_mul,map_inv,map_inv,
      Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv]
    refine (@pslConjugateOrInverse_equivalence Γ).trans h ?_
    exact ⟨(P.B (of false)).val⁻¹,Or.inl (by group)⟩

include P in
theorem aligned : ∃ Q : Planted K, IsConj (Q.B (of true)).val K.a := by
  obtain ⟨d,h|h⟩ := (@pslConjugateOrInverse_equivalence Γ).symm P.first
  · exact ⟨P,isConj_iff.mpr ⟨d,h.symm⟩⟩
  refine ⟨P.reverse,isConj_iff.mpr ⟨d,?_⟩⟩
  change d * (P.B (turn (of true))).val * d⁻¹ = K.a
  rw [turn_of,map_inv,Subgroup.coe_inv,h]

end Planted
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
