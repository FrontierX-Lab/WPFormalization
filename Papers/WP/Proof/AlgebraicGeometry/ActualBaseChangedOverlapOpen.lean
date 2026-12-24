import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! The open overlap of an actual modeled chart is the original
Cartesian pullback of its finite-stage open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S) (p : A ⟶ S)

/-- The actual refinement of a chosen open overlap is the scalar extension
of that same open over the later-stage base. -/
theorem actualBaseChangedOverlapOpen_refinement_isPullback {i j : I} (u : j ⟶ i)
    (W : (pullback (t.app i) p).Opens) :
    let f := (actualBaseChangedAffineTransitionDiagram D t p).map u
    IsPullback ((f ⁻¹ᵁ W).ι ≫ pullback.fst (t.app j) p) (f ∣_ W)
      (D.map u) (W.ι ≫ pullback.fst (t.app i) p) :=
  ((isPullback_morphismRestrict _ W).paste_vert
    (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p u)).flip

/-- The original open overlap after extension to the actual limit is the
Cartesian pullback of the finite-stage open overlap on its original chart. -/
theorem actualBaseChangedOverlapOpen_limit_isPullback (c : Cone D)
    (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q) (i : I)
    (W : (pullback (t.app i) p).Opens) :
    let f := (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i
    IsPullback ((f ⁻¹ᵁ W).ι ≫ pullback.fst q p) (f ∣_ W)
      (c.π.app i) (W.ι ≫ pullback.fst (t.app i) p) :=
  ((isPullback_morphismRestrict _ W).paste_vert
    (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i)).flip

end WP.AlgebraicGeometry.MarkedCurves
