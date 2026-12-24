import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartRestriction

/-! Scaling a pair of affine parameters determines the pullback through an open chart. -/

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

variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra S B] (ε : A →ₐ[R] R) (η : B →ₐ[S] S)

theorem open_frame_scaled (x : RingHom.ker ε.toRingHom) (y : RingHom.ker η.toRingHom)
    (e : conormal (sectionMap ε) ≅ unit (aff R))
    (s : unit (aff S) ⟶ conormal (sectionMap η))
    (hr : sectionImage (sectionMap ε) (generator ε x) = e.inv)
    (hs : sectionImage (sectionMap η) (generator η y) = s)
    (f : A →+* B) (g : aff S ⟶ aff R)
    (h : sectionMap η ≫ Spec.map (CommRingCat.ofHom f) = g ≫ sectionMap ε)
    (u : S) (hx : f x = algebraMap S B u * y.val)
    {j n : ℕ} (F : StableMarkedCurveFamily (aff R) j n) (i : Fin n)
    (z : aff A ⟶ F.prestable.curve) [IsOpenImmersion z]
    (hz : sectionMap ε ≫ z = F.prestable.marks i)
    (w : aff B ⟶ F.prestable.curve) (hw : Spec.map (CommRingCat.ofHom f) ≫ z = w)
    (h' : sectionMap η ≫ w = g ≫ F.prestable.marks i) :
    (framePullback g (stableMarkedCotangent_openChartIso F i z _ hz ≪≫ e).symm).hom ≫
        conormalMap (F.prestable.marks i) (sectionMap η) w g h' =
      Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫ s :=
  (restrict_then_apply F i z _ hz e _ _ g h w hw h').trans
    (affine_frame_scaled ε η x y e.inv s hr hs f g h u hx)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
