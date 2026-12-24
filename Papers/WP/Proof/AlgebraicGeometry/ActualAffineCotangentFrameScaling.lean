import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGeneratorScale

/-! A scalar relation in the coordinate ring gives the same relation between conormal frames. -/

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

theorem affine_frame_scaled (x : RingHom.ker ε.toRingHom) (y : RingHom.ker η.toRingHom)
    (r : unit (aff R) ⟶ conormal (sectionMap ε))
    (s : unit (aff S) ⟶ conormal (sectionMap η))
    (hr : sectionImage (sectionMap ε) (generator ε x) = r)
    (hs : sectionImage (sectionMap η) (generator η y) = s)
    (f : A →+* B) (g : aff S ⟶ aff R)
    (h : sectionMap η ≫ Spec.map (CommRingCat.ofHom f) = g ≫ sectionMap ε)
    (u : S) (hx : f x = algebraMap S B u * y.val) :
    sectionImage g r ≫
        conormalMap (sectionMap ε) (sectionMap η) (Spec.map (CommRingCat.ofHom f)) g h =
      Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫ s := by
  have he := conormal_scaled ε η f g h x y (algebraMap S B u) hx
  have ht : (sectionMap η).appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (algebraMap S B u)) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv u := by
    have h' := (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom η.toRingHom)) (algebraMap S B u)).symm
    exact h'.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of S)).inv (η.commutes u))
  rw [hr, hs, ht] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
