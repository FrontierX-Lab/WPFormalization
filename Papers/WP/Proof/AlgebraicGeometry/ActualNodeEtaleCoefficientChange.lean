import Papers.WP.Proof.AlgebraicGeometry.ActualNodeGroundFieldBaseChange

/-! The actual smooth and nodal charts over an étale field extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.Geometry.Prestable

/-- Viewing a genuine nodal field curve over an étale subfield preserves its
actual smooth opens and both of its étale node legs. -/
theorem atWorstNodal_comp_etale_field {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of L))
    (v : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [Etale v] (h : AtWorstNodal q) :
    AtWorstNodal (q ≫ v) := by
  intro x
  rcases h x with ⟨U, j, hj, y, hy, hs⟩ | hn
  · left
    let : SmoothOfRelativeDimension 1 (j ≫ q) := hs
    let : SmoothOfRelativeDimension 0 v := (Etale.iff_smoothOfRelativeDimension_zero v).mp inferInstance
    refine ⟨U, j, hj, y, hy, ?_⟩
    rw [← Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) ((j ≫ q) ≫ v))
  · right
    obtain ⟨c⟩ := hn
    let r := (Spec.preimage v).hom
    let d := nodeModelFieldProjection K L r
    have hV : Spec.map (CommRingCat.ofHom r) = v := Spec.map_preimage v
    have hCart := nodeModelFieldProjection_isPullback K L r
    rw [hV] at hCart
    let : Etale d := MorphismProperty.of_isPullback (P := @Etale) hCart.flip inferInstance
    let : Etale c.toNode := c.nodeEtale
    refine ⟨{ c with toNode := c.toNode ≫ d, nodeEtale := inferInstance, origin_point := ?_, ground_square := ?_ }⟩
    · rw [Scheme.Hom.comp_apply, c.origin_point]
      exact (nodeModelFieldProjection_eq_origin_iff K L r _).mpr rfl
    · rw [← Category.assoc, c.ground_square]
      simp only [Category.assoc]
      exact congrArg (c.toNode ≫ ·) hCart.w.symm

end WP.Geometry.Prestable
