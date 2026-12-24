import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFace

/-! Recover the ordered based pair from three chamber boundary classes. -/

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

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

namespace Face

variable (P : Face K)
local notation "L" => CutTree.componentStabilizer Γ K.axis P.v

theorem meridian_member : K.a ∈ L := P.root ▸ (P.basis (of true)).property
theorem second_member : K.b ∈ L := P.other ▸ (P.basis (of false)).property

theorem fixed_a : K.a • P.v = P.v :=
  (mem_componentStabilizer_iff _ _ _ _).mp P.meridian_member

theorem fixed_b : K.b • P.v = P.v :=
  (mem_componentStabilizer_iff _ _ _ _).mp P.second_member

theorem signed {u v : FreeGroup Bool}
    (h : pslConjugateOrInverse (P.basis u).val (P.basis v).val)
    (hu : P.unique (P.basis u).val) : IsConj u v ∨ IsConj u⁻¹ v := by
  obtain ⟨g,h|h⟩ := h
  · exact Or.inl (P.reflect (isConj_iff.mpr ⟨g,h.symm⟩) hu)
  have he : (P.basis u⁻¹).val = (P.basis u).val⁻¹ := by rw [map_inv]; rfl
  refine Or.inr (P.reflect ?_ ?_)
  · rw [he]
    exact isConj_iff.mpr ⟨g,h.symm⟩
  rw [he]
  intro d hd
  exact hu d ((inv_smul_eq_iff.mp hd).symm)

theorem recover {x y : Deck Γ} (hx : x • P.v = P.v) (hy : y • P.v = P.v)
    (ha : P.unique K.a) (hb : P.unique K.b) (hc : P.unique (K.b * K.a))
    (hA : IsConj K.a x) (hB : pslConjugateOrInverse K.b y)
    (hC : pslConjugateOrInverse (K.b * K.a) (y * x)) : label x y = w := by
  let X : L := ⟨x,(mem_componentStabilizer_iff _ _ _ _).mpr hx⟩
  let Y : L := ⟨y,(mem_componentStabilizer_iff _ _ _ _).mpr hy⟩
  let f : FreeGroup Bool →* FreeGroup Bool :=
    FreeGroup.lift fun t => P.basis.symm (if t then X else Y)
  have h₁ : (P.basis (f (of true))).val = x := by simp [f,X]
  have h₂ : (P.basis (f (of false))).val = y := by simp [f,Y]
  have ha' : IsConj (of true) (f (of true)) := P.reflect
    (by rw [P.root,h₁]; exact hA) (by rw [P.root]; exact ha)
  have hb' := P.signed (u := of false) (v := f (of false)) (by rw [P.other,h₂]; exact hB)
    (by rw [P.other]; exact hb)
  have hc' := P.signed (u := of false * of true) (v := f (of false * of true))
    (by simp only [map_mul,Subgroup.coe_mul,P.other,P.root,h₂,h₁]; exact hC)
    (by simp only [map_mul,Subgroup.coe_mul,P.other,P.root]; exact hc)
  obtain ⟨d,hd⟩ := positive f ha' hb' hc'
  rw [← K.names,eq_comm,label_eq]
  refine ⟨(P.basis d).val,?_,?_⟩
  · rw [← h₁,hd]
    simp [MulAut.conj_apply,P.root]
  rw [← h₂,hd]
  simp [MulAut.conj_apply,P.other]

end Face
end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
