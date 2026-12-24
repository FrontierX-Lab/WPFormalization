import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpandedFieldFibres
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The actual field fibres of the expansion on an étale chart are nodal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

/-- An étale neighbourhood of a nodal field-curve has the original geometric nodality property. -/
theorem atWorstNodal_comp_etale {K : Type} [Field K] {X Y : Scheme} (e : X ⟶ Y) [Etale e]
    (q : Y ⟶ Spec (CommRingCat.of K)) (h : AtWorstNodal q) : AtWorstNodal (e ≫ q) := by
  intro x
  rcases h (e x) with ⟨U, j, hj, u, hu, hs⟩ | ⟨c⟩
  · left
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := j) x u hu.symm
    let k := pullback.snd e j
    let : Etale k := inferInstance
    let : SmoothOfRelativeDimension 1 (j ≫ q) := hs
    refine ⟨pullback e j, pullback.fst e j, inferInstance, z, hz, ?_⟩
    rw [← Category.assoc, pullback.condition, Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (k ≫ j ≫ q))
  · right
    obtain ⟨c⟩ := c
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := e) (g := c.toCurve) x c.point c.curve_point.symm
    exact ⟨{
      U := pullback e c.toCurve
      toCurve := pullback.fst _ _
      toNode := pullback.snd _ _ ≫ c.toNode
      point := z
      curve_point := hz
      origin_point := by rw [Scheme.Hom.comp_apply, hz', c.origin_point]
      ground_square := by rw [← Category.assoc, pullback.condition, Category.assoc, c.ground_square, Category.assoc]
    }⟩

end WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open WP.Geometry.Prestable

variable {B : Type} [CommRing B] (u v : B)

local instance etaleFieldOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

variable {C : Scheme} (e : C ⟶ Spec (CommRingCat.of (OriginalRing u v))) [Etale e]

/-- The actual expanded étale chart has at-worst-nodal Cartesian field fibres. -/
theorem expandedEtaleChart_fieldFibre_atWorstNodal {K : Type} [Field K] (f : B →+* K) :
    AtWorstNodal (pullback.snd (expandedEtaleChart_projection u v e) (Spec.map (CommRingCat.ofHom f))) := by
  let p := expandedProjection u v
  let r := pullback.fst (contraction u v) e
  let y := Spec.map (CommRingCat.ofHom f)
  let h := (IsPullback.of_hasPullback p y).flip
  let h' := (IsPullback.of_hasPullback (r ≫ p) y).flip
  let etalePullback := h'.of_right' h
  let β := h.lift (pullback.snd (r ≫ p) y) (pullback.fst (r ≫ p) y ≫ r) (by rw [h'.w, Category.assoc])
  let : Etale r := inferInstance
  let : Etale β := MorphismProperty.of_isPullback (P := @Etale) etalePullback.flip inferInstance
  have hp : AtWorstNodal (pullback.snd p y) := expandedProjection_fieldFibre_atWorstNodal u v f
  have hb := atWorstNodal_comp_etale β (pullback.snd p y) hp
  have hw : β ≫ pullback.snd p y = pullback.snd (r ≫ p) y := h.lift_fst _ _ _
  rw [hw] at hb
  exact hb

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
