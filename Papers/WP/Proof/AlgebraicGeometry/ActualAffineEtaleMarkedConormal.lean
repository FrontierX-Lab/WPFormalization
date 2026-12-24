import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFlatMarkedConormal
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal

/-! The actual marked conormal on an affine étale chart, on an open containing the entire section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

/-- One actual principal open of the original affine étale chart contains
its entire marked section and its canonical conormal comparison is an isomorphism. -/
theorem actualAffineEtaleMarkedConormal_exists {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [IsNoetherianRing B]
    (ε : A →ₐ[R] R) (η : B →ₐ[R] R) (j : A →ₐ[R] B)
    (hj : j.toRingHom.Etale) (h : η.comp j = ε) :
    ∃ d : B, η d = 1 ∧
      let L := Localization.Away d
      let f : A →ₐ[R] L := (IsScalarTower.toAlgHom R B L).comp j
      ∃ (η' : L →ₐ[R] R) (h' : η'.comp f = ε),
        (∀ b, η' (algebraMap B L b) = η b) ∧
          IsIso (conormalMap (Spec.map (CommRingCat.ofHom ε.toRingHom))
            (Spec.map (CommRingCat.ofHom η'.toRingHom))
            (Spec.map (CommRingCat.ofHom f.toRingHom)) (𝟙 _)
            (actualAffineFlatSection_markSquare ε η' f h')) := by
  obtain ⟨d, hd, η', hEval, hKer⟩ := relativeEtaleMarkedSectionIdeal_onPrincipalOpen ε η j hj.formallyEtale h
  let L := Localization.Away d
  let f : A →ₐ[R] L := (IsScalarTower.toAlgHom R B L).comp j
  have h' : η'.comp f = ε := by
    ext a
    change η' (algebraMap B L (j a)) = ε a
    rw [hEval]
    exact AlgHom.congr_fun h a
  have hLoc : (algebraMap B L).Flat := (RingHom.flat_algebraMap_iff).mpr
    (IsLocalization.flat L (Submonoid.powers d))
  have hFlat : f.toRingHom.Flat := ((RingHom.Etale.iff_flat_and_formallyUnramified.mp hj).1).comp hLoc
  exact ⟨d, hd, η', h', hEval, actualAffineFlatSection_conormalMap_isIso ε η' f h' hFlat hKer.symm⟩

end WP.AlgebraicGeometry.MarkedCurves
