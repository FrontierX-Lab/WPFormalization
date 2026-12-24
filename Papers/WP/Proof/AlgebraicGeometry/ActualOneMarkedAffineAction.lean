import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedLocalScale

/-! Lift a marked coordinate comparison to its affine chart at infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {R S : Type} [CommRing R] [CommRing S] {A B : R} {C D : S}

theorem Reads.lift {v : projectiveCurve S C D ⟶ projectiveCurve R A B} {u : S}
    (r : Reads v u) {g : aff S ⟶ aff R} (hv : mark S C D ≫ v = g ≫ mark R A B) :
    ∃ f : normalizedChartRing R A B 1 →+* normalizedChartRing S C D 1,
      infinityMark S C D ≫ Spec.map (CommRingCat.ofHom f) = g ≫ infinityMark R A B ∧
      Spec.map (CommRingCat.ofHom f) ≫ infinityOpen R A B = infinityOpen S C D ≫ v ∧
      f (normalizedChartVariable R A B 1 0) =
        algebraMap S (normalizedChartRing S C D 1) u * normalizedChartVariable S C D 1 0 := by
  obtain ⟨f, hf, hx⟩ := r
  refine ⟨f, ?_, hf, hx⟩
  apply (cancel_mono (infinityOpen R A B)).mp
  rw [Category.assoc, Category.assoc,
    show infinityMark R A B ≫ infinityOpen R A B = _ from infinity_factor R A B, hf]
  exact mark_square hv

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
