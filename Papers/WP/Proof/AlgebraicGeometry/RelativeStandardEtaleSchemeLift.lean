import Papers.WP.Proof.AlgebraicGeometry.RelativeStandardEtaleChartLift
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Pullbacks

/-! A standard étale scheme chart over a quotient is the Cartesian pullback of an actual étale lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry

variable {R S T : Type w} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]

/-- The lift of an affine standard étale chart retains the original chart as a Cartesian square. -/
theorem standardEtaleSchemeChart_lift (h : Function.Surjective (algebraMap R S))
    (P : StandardEtalePresentation S T) :
    ∃ (Q : StandardEtalePair R) (e : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of Q.Ring)),
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) ∧
      IsPullback e (Spec.map (CommRingCat.ofHom (algebraMap S T)))
        (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  obtain ⟨Q, ⟨ε⟩⟩ := standardEtalePresentation_lift h P
  let eRing : CommRingCat.of Q.Ring ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (ε.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom)
  refine ⟨Q, Spec.map eRing, ?_, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  · apply isPullback_SpecMap_of_isPushout
    refine (CommRingCat.isPushout_tensorProduct R S Q.Ring).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ε.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
      rfl
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      change ε ((s : S) ⊗ₜ[R] (1 : Q.Ring)) = algebraMap S T s
      exact ε.commutes s

end WP.AlgebraicGeometry
