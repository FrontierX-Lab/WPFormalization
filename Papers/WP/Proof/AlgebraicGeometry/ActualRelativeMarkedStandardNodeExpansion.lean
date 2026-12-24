import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedStandardNodeChart

/-! The genuine marked common chart gives the actual proper expansion with its original smooth mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- The existing actual marked node expansion on the common chart is proper over that chart,
flat and locally of finite presentation over the true base, and has its genuine smooth mark. -/
theorem actualRelativeMarkedStandardNodeExpansion_exists
    {B : Type} [CommRing B] {S X Z : Scheme}
    (f : X ⟶ S) (v : Spec (CommRingCat.of B) ⟶ S)
    (l : Z ⟶ pullback f v) (τ : Spec (CommRingCat.of B) ⟶ Z) (u w : B)
    (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Etale n]
    (hGround : l ≫ pullback.snd f v = n ≫ relativeAffineNodeProjection (u * w))
    (hMark : τ ≫ n = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom)) :
    ∃ (E : Scheme) (k : E ⟶ Z) (μ : Spec (CommRingCat.of B) ⟶ E),
      let p := k ≫ l ≫ pullback.snd f v
      IsProper k ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
        μ ≫ k = τ ∧ Nonempty (SmoothSectionNeighbourhood p μ) := by
  let E := expandedEtaleChart u w n
  let k := expandedEtaleChart_toOriginal u w n
  let μ := expandedEtaleChart_mark u w n τ hMark
  have hProj : expandedEtaleChart_projection u w n = k ≫ l ≫ pullback.snd f v := by
    rw [hGround]
    change pullback.fst (contraction u w) n ≫
        (contraction u w ≫ relativeAffineNodeProjection (u * w)) =
      pullback.snd (contraction u w) n ≫ n ≫ relativeAffineNodeProjection (u * w)
    rw [← Category.assoc, pullback.condition, Category.assoc]
  refine ⟨E, k, μ, expandedEtaleChart_toOriginal_isProper u w n, ?_, ?_,
    expandedEtaleChart_mark_contract u w n τ hMark, ?_⟩
  · rw [← hProj]
    exact expandedEtaleChart_projection_flat u w n
  · rw [← hProj]
    exact expandedEtaleChart_projection_locallyOfFinitePresentation u w n
  · rw [← hProj]
    exact ⟨expandedEtaleChart_mark_smoothNeighbourhood u w n τ hMark⟩

end WP.AlgebraicGeometry
