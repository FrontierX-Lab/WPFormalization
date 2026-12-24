import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.AffineMarkedIdealInclusion
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChangeSections
import Papers.WP.Proof.Geometry.ActualPulledSectionComposition

/-! A generator of an augmentation ideal and its image in the intrinsic conormal. -/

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

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)

abbrev sectionMap : aff R ⟶ aff A := Spec.map (CommRingCat.ofHom ε.toRingHom)

def generator (x : RingHom.ker ε.toRingHom) : unit (aff A) ⟶ ideal (sectionMap ε) :=
  (actualGlobalUnitSectionEquiv _).symm ((affineSectionIdealAssociatedIso ε).hom.app ⊤
    ((tilde.adjunction (R := CommRingCat.of A)).unit.app
      (ModuleCat.of A (RingHom.ker ε.toRingHom)) x))

theorem generator_value (x : RingHom.ker ε.toRingHom) :
    (generator ε x).app ⊤ (1 : Γ(aff A, ⊤)) =
      (affineSectionIdealAssociatedIso ε).hom.app ⊤
        ((tilde.adjunction (R := CommRingCat.of A)).unit.app
          (ModuleCat.of A (RingHom.ker ε.toRingHom)) x) :=
  (actualGlobalUnitSectionEquiv (ideal (sectionMap ε))).apply_symm_apply _

theorem generator_inclusion (x : RingHom.ker ε.toRingHom) :
    (inclusion (sectionMap ε)).app ⊤ ((generator ε x).app ⊤ (1 : Γ(aff A, ⊤))) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv x.val := by
  rw [generator_value]
  exact affineSectionIdealAssociatedIso_generator_inclusion ε x

section Comparison

variable {X Y Z W : Scheme.{0}} (σ : X ⟶ Y) (τ : Z ⟶ W)
    (f : W ⟶ Y) (g : Z ⟶ X) (h : τ ≫ f = g ≫ σ)

theorem generator_conormal (s : unit Y ⟶ ideal σ) :
    sectionImage g (sectionImage σ s) ≫ conormalMap σ τ f g h =
      sectionImage τ (sectionImage f s ≫ Comparison.beta σ τ f g h) := by
  simp only [conormalMap, Iso.app_hom, Iso.app_inv]
  rw [sectionImage_comp_assoc, sectionImage_congr_assoc, sectionImage_comp_inv_assoc,
    sectionImage_post]

theorem generator_beta (s : unit Y ⟶ ideal σ) :
    (inclusion τ).app ⊤ ((sectionImage f s ≫ Comparison.beta σ τ f g h).app ⊤
      (1 : Γ(W, ⊤))) =
      f.appTop ((inclusion σ).app ⊤ (s.app ⊤ (1 : Γ(Y, ⊤)))) := by
  change ((sectionImage f s ≫ Comparison.beta σ τ f g h) ≫ inclusion τ).app ⊤
    (1 : Γ(W, ⊤)) = _
  rw [sectionImage, Category.assoc, Category.assoc, actualPulledSectionValue,
    Adjunction.homEquiv_naturality_right]
  have hb : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Comparison.beta σ τ f g h) = Comparison.theta σ τ f g h := Equiv.apply_symm_apply _ _
  rw [hb, theta_inclusion]
  rfl

end Comparison

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
