import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChainOpenStability

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

theorem preimage_preirreducible (k : D ⟶ Y) [IsOpenImmersion k] {A : Set Y}
    (ha : IsPreirreducible A) : IsPreirreducible (k ⁻¹' A) := by
  intro P Q hp hq h₁ h₂
  obtain ⟨x, hx, hx'⟩ := h₁
  obtain ⟨y, hy, hy'⟩ := h₂
  obtain ⟨z, hz, ⟨u, hu, rfl⟩, v, hv, he⟩ := ha (k '' P) (k '' Q)
    (k.isOpenEmbedding.isOpenMap _ hp) (k.isOpenEmbedding.isOpenMap _ hq)
    ⟨k x, hx, x, hx', rfl⟩ ⟨k y, hy, y, hy', rfl⟩
  exact ⟨u, hz, hu, k.isOpenEmbedding.injective he ▸ hv⟩

/-- Intersection with a geometrically irreducible chart of one factor on an
open where projection to that factor is itself an open immersion. -/
theorem preirreducible_strip {S : Scheme.{0}} (r : Y ⟶ S) (q : X ⟶ S)
    (y : Spec (CommRingCat.of K) ⟶ S) (d : D ⟶ X) (c : X ⟶ Y) [IsOpenImmersion (d ≫ c)]
    (hc : c ≫ r = q) (w : U ⟶ Y) [GeometricallyIrreducible (w ≫ r)] :
    IsPreirreducible ((pullback.fst q y) ⁻¹' Set.range d ∩
      (pullback.fst q y ≫ c) ⁻¹' Set.range w) := by
  let e := pullback.fst q y
  let f := pullback.fst r y
  let i := pullback.fst e d
  let j := pullback.snd e d
  have hw : (j ≫ d ≫ c) ≫ r = (i ≫ pullback.snd q y) ≫ y := by
    rw [Category.assoc, Category.assoc, hc, ← Category.assoc,
      show j ≫ d = i ≫ e from pullback.condition.symm, Category.assoc]
    rw [show e ≫ q = pullback.snd q y ≫ y from pullback.condition, Category.assoc]
  let k := pullback.lift _ _ hw
  have hk : IsPullback j k (d ≫ c) f := by
    apply IsPullback.of_bot _ (pullback.lift_fst _ _ hw).symm (IsPullback.of_hasPullback r y)
    rw [show k ≫ pullback.snd r y = i ≫ pullback.snd q y from pullback.lift_snd _ _ _,
      Category.assoc, hc]
    exact (IsPullback.of_hasPullback e d).flip.paste_vert (IsPullback.of_hasPullback q y)
  have : IsOpenImmersion k := MorphismProperty.of_isPullback hk inferInstance
  have : IrreducibleSpace ↥(pullback f w) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace y _ _
      ((IsPullback.of_hasPullback f w).flip.paste_vert (IsPullback.of_hasPullback r y))
  have hr : IsPreirreducible (Set.range (pullback.fst f w)) := by
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image _
      (pullback.fst f w).continuous.continuousOn
  have hn := (preimage_preirreducible k hr).image i i.continuous.continuousOn
  have he : k ≫ f = i ≫ e ≫ c := by
    rw [← hk.w, ← Category.assoc, show j ≫ d = i ≫ e from pullback.condition.symm, Category.assoc]
  rw [Scheme.Pullback.range_fst, ← Set.preimage_comp] at hn
  change IsPreirreducible (i '' ((k ≫ f) ⁻¹' Set.range w)) at hn
  rw [he] at hn
  change IsPreirreducible (i '' (i ⁻¹' ((e ≫ c) ⁻¹' Set.range w))) at hn
  rw [Set.image_preimage_eq_inter_range, Set.inter_comm] at hn
  unfold i at hn
  rw [Scheme.Pullback.range_fst] at hn
  exact hn

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
