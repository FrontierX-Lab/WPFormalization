import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairFixed

/-! Pull a labelled parabolic into the chosen child using its unique fixed chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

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

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

variable {T : Fixed} {w : S.Words} {K : NeckCut S 1 w}
    (v : Vertex S.Source.val K.axis) (f : Deck T.Source.val →* Deck S.Source.val)
    (hf : ∀ d, f d • v = v) (ho : ∀ g : Deck S.Source.val, g • v = v → ∃ d, f d = g)
    {u : Vertex S.Source.val K.axis} {i : Fin S.n}
    {x : Deck T.Source.val} {a : Deck S.Source.val}

include hf in
theorem transport (hc : pslConjugateOrInverse (S.P.generator i) (f x))
    (ha : pslConjugateOrInverse (S.P.generator i) a) (hu : a • u = u) :
    ∃ (t : Deck Γ) (d : Deck T.Source.val), t • v = u ∧
      pslConjugateOrInverse x d ∧ a = t * f d * t⁻¹ := by
  have eq := @pslConjugateOrInverse_equivalence Γ
  obtain ⟨t,ht⟩ := eq.trans (eq.symm hc) ha
  have he : ∃ d, pslConjugateOrInverse x d ∧ a = t * f d * t⁻¹ := by
    rcases ht with h|h
    · exact ⟨x,(@pslConjugateOrInverse_equivalence T.Source.val).refl _,h⟩
    exact ⟨x⁻¹,⟨1,Or.inr (by simp)⟩,by rw [map_inv]; exact h⟩
  obtain ⟨d,hd,he⟩ := he
  have hv : a • t • v = t • v := by rw [he,mul_smul,inv_smul_smul,mul_smul,hf]
  have h := parabolic_fixes_unique_native_component Γ K.axis K.simple a (cusp a ⟨i,ha⟩)
  exact ⟨t,d,h.unique hv hu,hd,he⟩

include hf ho in
theorem pull (hc : pslConjugateOrInverse (S.P.generator i) (f x))
    (ha : pslConjugateOrInverse (S.P.generator i) a) (hu : a • u = u)
    (t : Deck Γ) (ht : t • v = u) :
    ∃ d, pslConjugateOrInverse x d ∧ a = t * f d * t⁻¹ := by
  obtain ⟨s,b,hs,hb,he⟩ := transport v f hf hc ha hu
  have hh : (t⁻¹*s) • v = v := by rw [mul_smul,hs,← ht,inv_smul_smul]
  obtain ⟨d,hd⟩ := ho _ hh
  refine ⟨d * b * d⁻¹,pslConjugateOrInverse_equivalence.trans hb ⟨d,Or.inl rfl⟩,?_⟩
  rw [he,map_mul,map_mul,map_inv,hd]
  group

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
