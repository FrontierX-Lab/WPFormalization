import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! A primitive axial word on the actual intrinsic frontier has exactly
one original physical boundary label in its own chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

omit [DiscreteTopology l.group] in
private theorem native_axis_class_eq_iff (a b : PSLAxis Γ) :
    Classes.classOf l.group (axisToNative Γ l a) = Classes.classOf l.group (axisToNative Γ l b) ↔
      pslConjugateOrInverse a.deck b.deck := by
  rw [Classes.class_eq_iff]
  let E := axisDeckEquiv Γ l
  constructor
  · rintro ⟨d,h | h⟩
    · refine ⟨E d,Or.inl ?_⟩
      simpa only [axisToNative,E,map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg E h
    · refine ⟨E d,Or.inr ?_⟩
      simpa only [axisToNative,E,map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg E h
  · rintro ⟨d,h | h⟩
    · refine ⟨E.symm d,Or.inl ?_⟩
      change E.symm b.deck = _
      simpa only [axisToNative,map_mul,map_inv] using congrArg E.symm h
    · refine ⟨E.symm d,Or.inr ?_⟩
      change E.symm b.deck = _
      simpa only [axisToNative,map_mul,map_inv] using congrArg E.symm h

/-- The complete native boundary catalogue identifies a primitive
frontier word up to conjugacy in the piece group itself. -/
theorem exists_unique_native_primitive_boundary_label
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {k : ℕ}
    (B : BoundarySystem Γ k)
    (hGeo : LocallyGeodesicBoundary (CoreCover.coreDomain (Deck Γ)))
    (d : Deck Γ) (hAx : IsAxial (d : PSL2)) (hPrim : IsPrimitiveDeck Γ d)
    (hFr : axisSet (d : PSL2) ⊆ frontier (CoreCover.coreDomain (Deck Γ))) :
    ∃! i, pslConjugateOrInverse d (B.axis i).deck := by
  obtain ⟨f,hf,p,hp,hTrans⟩ := hAx
  let a : PSLAxis Γ := ⟨d,f,hf,p,hp,hTrans,hPrim.2⟩
  let C := CoreCover.coreDomain (Deck Γ)
  let c : BoundaryPrimitiveClass l.group C := ⟨Classes.classOf l.group (axisToNative Γ l a),by
    rw [Classes.trace_classOf]
    rintro _ ⟨x,hx,rfl⟩
    have he : range f = axisSet (d : PSL2) := (axisSet_eq_range d f hf p hp hTrans).symm
    rw [←mem_preimage,preimage_frontier l.group C (core_invariant_sl Γ l)]
    exact hFr (he ▸ hx)⟩
  let E := nativeBoundaryPrimitiveEquiv Γ l B hGeo
  have hLabel (i : Fin k) : c = E i ↔ pslConjugateOrInverse d (B.axis i).deck := by
    have hc : c.val = Classes.classOf l.group (axisToNative Γ l a) := rfl
    have hi : (E i).val = Classes.classOf l.group (axisToNative Γ l (B.axis i)) := rfl
    have hSub : c = E i ↔ c.val = (E i).val := ⟨congrArg Subtype.val,Subtype.ext⟩
    rw [hSub,hc,hi]
    exact native_axis_class_eq_iff Γ l a (B.axis i)
  let i := E.symm c
  have hi : E i = c := E.apply_symm_apply c
  refine ⟨i,(hLabel i).mp hi.symm,fun j hj => ?_⟩
  exact E.injective (((hLabel j).mpr hj).symm.trans hi.symm)

end WP.V5.GenuineChildCut
