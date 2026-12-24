import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleInfinitesimalTest
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopkinsLevitzki

/-! Infinitesimal lifting at complex points, tested on one-dimensional small extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {X Y : Scheme.{0}}

/-- The small extension test using a chosen complex residue map.
The reduced point and the thickening have the same underlying topological space. -/
def Condition (p : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ (s : Spec (CommRingCat.of A) ⟶ Y), s ≫ q = Spec.map (CommRingCat.ofHom σ) →
        ∀ z : Spec (CommRingCat.of (A ⧸ Ideal.span {x})) ⟶ X,
          z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x}))) ≫ s →
          ∃! t : Spec (CommRingCat.of A) ⟶ X,
            t ≫ p = s ∧ Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.mk (Ideal.span {x}))) ≫ t = z

end WP.AlgebraicGeometry.LocalArtinEtale
