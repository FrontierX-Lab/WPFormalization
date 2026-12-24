import Papers.WP.Proof.Local.CyclicSupport.Classification

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking

/-- The fixed source catalog recognizes its own actual PSL axis, without
assuming equality of parameterizations or an arbitrary primitive map. -/
theorem sourceCurveAxis_class (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (C : PrimitiveGeometry.{u,v} S) (q : C.Primitive) :
    C.classOf (axisToSource S hc h (sourceCurveAxis S C h q)) = q := by
  calc
    _ = C.classOf (C.representative q) := by
      apply (C.class_eq_iff _ _).mpr
      refine ⟨1,Or.inl ?_⟩
      simp only [one_mul,inv_one,mul_one]
      change (C.representative q).deck =
        sourceDeckEquiv S ((sourceDeckEquiv S).symm (C.representative q).deck)
      exact ((sourceDeckEquiv S).apply_symm_apply _).symm
    _ = q := C.class_representative q

end WP.V5.Local.CyclicCosets
