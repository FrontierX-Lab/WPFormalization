import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasSpans
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteBaseChangedOverlapMaps

/-! The literal scalar chart maps commute with later coefficient changes,
and refine to the same scalar maps at the later stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A B : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (p : A ⟶ S) (q : B ⟶ S) (f : B ⟶ A) (hf : f ≫ p = q)

theorem actualBaseChangedOverlapMap_refine_scalarChartMap {i j : I} (u : j ⟶ i) :
    actualBaseChangedOverlapMap_refine D t q p u (actualScalarChartMap (t.app i) p q f hf)
        (actualScalarChartMap_fst _ _ _ _ _) =
      actualScalarChartMap (t.app j) p q f hf := by
  apply pullback.hom_ext
  · rw [actualBaseChangedOverlapMap_refine_fst, actualScalarChartMap_fst]
  · rw [actualBaseChangedOverlapMap_refine_snd, actualScalarChartMap_snd,
      ← Category.assoc, actualScalarChartMap_snd]
    rw [show (actualBaseChangedAffineTransitionDiagram D t q).map u ≫
      pullback.snd (t.app i) q = pullback.snd (t.app j) q from pullback.lift_snd _ _ _]

theorem actualBaseChangedAffineTransitionCone_scalarChartMap
    (c : Cone D) (b : c.pt ⟶ S) (hb : ∀ i, c.π.app i ≫ t.app i = b) (i : I) :
    (actualBaseChangedAffineTransitionCone D t q c b hb).π.app i ≫
      actualScalarChartMap (t.app i) p q f hf =
    actualScalarChartMap b p q f hf ≫
      (actualBaseChangedAffineTransitionCone D t p c b hb).π.app i := by
  apply pullback.hom_ext
  · simp [actualBaseChangedAffineTransitionCone]
  · simp [actualBaseChangedAffineTransitionCone]

end WP.AlgebraicGeometry.MarkedCurves
