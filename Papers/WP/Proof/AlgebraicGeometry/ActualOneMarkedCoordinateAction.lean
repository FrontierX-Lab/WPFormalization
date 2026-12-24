import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenFrameScaling

/-! Read the original normalized frame on a geometric point compared via a marked cubic. -/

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

open ComplexEtale

variable {R S : Type} [CommRing R] [CommRing S] {A B : R} {C D : S}
local notation "X" => aff (normalizedChartRing R A B 1)
local notation "Y" => aff (normalizedChartRing S C D 1)

set_option maxHeartbeats 79000 in
-- Specialize the affine law to an arbitrary marked open chart of Weierstrass type.
theorem coordinate_action {j n : ℕ} (F : StableMarkedCurveFamily (aff R) j n) (i : Fin n)
    (z : (X) ⟶ F.prestable.curve) [IsOpenImmersion z]
    (hz : sectionMap (infinityAugmentation R A B) ≫ z = F.prestable.marks i)
    (f : normalizedChartRing R A B 1 →+* normalizedChartRing S C D 1)
    (g : aff S ⟶ aff R) (h : infinityMark S C D ≫ Spec.map (CommRingCat.ofHom f) =
      g ≫ infinityMark R A B) (u : S)
    (hx : f (infinityGenerator R A B).val =
      algebraMap S (normalizedChartRing S C D 1) u * (infinityGenerator S C D).val)
    (w : (Y) ⟶ F.prestable.curve) (hw : Spec.map (CommRingCat.ofHom f) ≫ z = w)
    (h' : infinityMark S C D ≫ w = g ≫ F.prestable.marks i) :
    let ε := infinityAugmentation R A B
    let η := infinityAugmentation S C D
    let e : conormal (sectionMap ε) ≅ unit (aff R) := parameterIso R A B
    let s : unit (aff S) ⟶ conormal (sectionMap η) := (parameterIso S C D).inv
    (framePullback g (stableMarkedCotangent_openChartIso F i z (sectionMap ε) hz ≪≫ e).symm).hom ≫
        conormalMap (F.prestable.marks i) (sectionMap η) w g h' =
      Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫ s :=
  open_frame_scaled (infinityAugmentation R A B) (infinityAugmentation S C D)
    (infinityGenerator R A B) (infinityGenerator S C D) (parameterIso R A B)
    (parameterIso S C D).inv (parameter_section R A B) (parameter_section S C D)
    f g h u hx F i z hz w hw h'


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
