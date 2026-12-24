import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFaceMove

/-! Transport a root gap in its physical orientation, including the ordered return label. -/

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

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

theorem signed_move {x y : Deck Γ} (f : MulAut (Deck Γ))
    (h : pslConjugateOrInverse x y) : pslConjugateOrInverse (f x) (f y) := by
  obtain ⟨d,h|h⟩ := h
  · exact ⟨f d,Or.inl (by rw [h,map_mul,map_mul,map_inv])⟩
  exact ⟨f d,Or.inr (by rw [h,map_mul,map_mul,map_inv,map_inv])⟩

theorem signs {x y z t : Deck Γ} (f : MulAut (Deck Γ))
    (hx : pslConjugateOrInverse x z) (hy : pslConjugateOrInverse y t)
    (h : pslConjugateOrInverse t (f z)) : pslConjugateOrInverse y (f x) := by
  have hr := @pslConjugateOrInverse_equivalence S.Source.val
  exact hr.trans (hr.trans hy h) (hr.symm (signed_move (S := S) f hx))

theorem based (P : Face K) (Q : Face K') (f : S.M.geometricAut)
    (E : Vertex Γ K.axis ≃ Vertex Γ K'.axis)
    (hE : ∀ (g : Deck Γ) v, E (g • v) = f.val g • E v)
    (hp : IsParabolicPSL (K'.a : PSL2)) (hb : Q.unique K'.b) (hc : Q.unique (K'.b * K'.a))
    (hA : IsConj K'.a (f.val K.a)) (hB : pslConjugateOrInverse K'.b (f.val K.b))
    (hC : pslConjugateOrInverse (K'.b * K'.a) (f.val (K.b * K.a))) :
    mappingClassOf S.P S.M f • w = w' := by
  obtain ⟨d,hd⟩ := isConj_iff.mp hA
  let t := MulAut.conj d⁻¹
  have ha : t (f.val K.a) = K'.a := by rw [← hd,MulAut.conj_apply]; group
  have hh (x : Deck Γ) (hx : x • P.v = P.v) :
      t (f.val x) • (d⁻¹ • E P.v) = d⁻¹ • E P.v := by
    rw [MulAut.conj_apply,inv_inv,mul_smul,smul_inv_smul,mul_smul,← hE,hx]
  have hEq : d⁻¹ • E P.v = Q.v := by
    have h := hh K.a P.fixed_a
    rw [ha] at h
    obtain ⟨_,_,he⟩ := parabolic_fixes_unique_native_component Γ K'.axis K'.simple K'.a hp
    exact (he _ h).trans (he Q.v Q.fixed_a).symm
  have hm (x : Deck Γ) (hx : x • P.v = P.v) : t (f.val x) • Q.v = Q.v := hEq ▸ hh _ hx
  have ht (x : Deck Γ) : pslConjugateOrInverse x (t x) := ⟨d⁻¹,Or.inl rfl⟩
  have hr := @pslConjugateOrInverse_equivalence S.Source.val
  rw [← K.names,smul_label]
  refine (label_eq.mpr ⟨d⁻¹,rfl,rfl⟩ : label (f.val K.a) (f.val K.b) =
    label (t (f.val K.a)) (t (f.val K.b))).trans ?_
  apply Q.recover (hm _ P.fixed_a) (hm _ P.fixed_b) (Q.parabolic _ hp Q.fixed_a) hb hc
  · rw [ha]
  · exact hr.trans hB (ht _)
  rw [← map_mul,← map_mul]
  exact hr.trans hC (ht _)

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
