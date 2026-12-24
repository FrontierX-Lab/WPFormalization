import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedInfinityGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedInfinityScaling
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCotangentFrameScaling

/-! The affine generator transforms under the intrinsic cotangent pullback. -/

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

abbrev infinityMark (R : Type) [CommRing R] (A B : R) :=
  sectionMap (infinityAugmentation R A B)

theorem mark_square {v : projectiveCurve S C D ⟶ projectiveCurve R A B}
    {g : aff S ⟶ aff R} (hv : mark S C D ≫ v = g ≫ mark R A B) :
    infinityMark S C D ≫ infinityOpen S C D ≫ v = g ≫ mark R A B := by
  rw [← Category.assoc, show infinityMark S C D ≫ infinityOpen S C D = _ from
    infinity_factor S C D]
  exact hv

set_option maxHeartbeats 70000 in
-- Apply the conormal calculation to the selected affine generators.
theorem chart_scalar (f : normalizedChartRing R A B 1 →+* normalizedChartRing S C D 1)
    (g : aff S ⟶ aff R) (h : infinityMark S C D ≫ Spec.map (CommRingCat.ofHom f) =
      g ≫ infinityMark R A B) (u : S)
    (hx : f (infinityGenerator R A B).val =
      algebraMap S (normalizedChartRing S C D 1) u * (infinityGenerator S C D).val) :
    let ε := infinityAugmentation R A B
    let η := infinityAugmentation S C D
    let r : unit (aff R) ⟶ conormal (sectionMap ε) := (parameterIso R A B).inv
    let s : unit (aff S) ⟶ conormal (sectionMap η) := (parameterIso S C D).inv
    sectionImage g r ≫ conormalMap (sectionMap ε)
        (sectionMap η) (Spec.map (CommRingCat.ofHom f)) g h =
      Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫
        s :=
  affine_frame_scaled (infinityAugmentation R A B) (infinityAugmentation S C D)
    (infinityGenerator R A B) (infinityGenerator S C D) (parameterIso R A B).inv
    (parameterIso S C D).inv (parameter_section R A B) (parameter_section S C D) f g h u hx


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
