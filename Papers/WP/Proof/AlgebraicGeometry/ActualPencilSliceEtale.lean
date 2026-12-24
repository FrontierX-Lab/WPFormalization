import Mathlib.RingTheory.Polynomial.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceCompletion

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] (a : R →+* S)
    (c : ℂ →+* R) (w : S →+* ℂ)

/-- Existence alone for the actual projection from the comparison,
with no uniqueness and no prior choice of tangent coordinates. -/
def Lifts : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (s : R →+* A) (ρ : A →+* ℂ), ρ.comp (s.comp c) = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ z : S →+* (A ⧸ Ideal.span {x}),
        z.comp a = (Ideal.Quotient.mk (Ideal.span {x})).comp s →
        ∃ t : S →+* A, t.comp a = s ∧ (Ideal.Quotient.mk (Ideal.span {x})).comp t = z

variable {ι : Type} (y : ι → S)

theorem augmented (h : Lifts a c) (hy : Coordinates a w y) :
    PointTest (eval₂Hom a y) (C.comp c) w := by
  intro A _ _ _ s ρ he x hx hxm hk z hz u hu hw
  let s₀ := s.comp C
  let E : Socle ℂ A := ⟨s₀.comp c, ρ, he, x, hx, hxm, hk⟩
  have hz₀ : z.comp a = E.q.comp s₀ := by
    apply RingHom.ext
    intro r
    have e := DFunLike.congr_fun hz (C r)
    rw [RingHom.comp_apply, eval₂Hom_C] at e
    exact e
  obtain ⟨t, ht, ht'⟩ := h s₀ ρ he x hx hxm hk z hz₀
  have ht₁ : E.ρ.comp t = w := by
    change ρ.comp t = w
    rw [← hu, RingHom.comp_assoc, ht', hw]
  have ax (i : ι) : eval₂Hom a y (X i) = y i := by simp
  have hr (i : ι) : E.q (s (X i)) = E.q (t (y i)) := by
    have e := DFunLike.congr_fun hz (X i)
    rw [RingHom.comp_apply, ax] at e
    exact e.symm.trans (DFunLike.congr_fun ht' _).symm
  obtain ⟨l, ⟨hl, hl', hl₁⟩, hl₂⟩ := hy.correct E t ht₁ (fun i => s (X i)) hr
  refine ⟨l, ⟨?_, hl'.trans ht'⟩, ?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, eval₂Hom_C]
      exact DFunLike.congr_fun (hl.trans ht) r
    intro i
    rw [RingHom.comp_apply, ax]
    exact hl₁ i
  rintro k ⟨h₁, h₂⟩
  refine hl₂ k ⟨?_, h₂.trans ht'.symm, ?_⟩
  · rw [ht]
    apply RingHom.ext
    intro r
    have e := DFunLike.congr_fun h₁ (C r)
    rw [RingHom.comp_apply, eval₂Hom_C] at e
    exact e
  intro i
  have e := DFunLike.congr_fun h₁ (X i)
  rw [RingHom.comp_apply, ax] at e
  exact e

variable [Algebra ℂ R] [Algebra ℂ S]

def augmentedMap (f : R →ₐ[ℂ] S) : MvPolynomial ι R →ₐ[ℂ] S where
  __ := eval₂Hom f.toRingHom y
  commutes' r := by
    rw [IsScalarTower.algebraMap_eq ℂ R (MvPolynomial ι R), RingHom.comp_apply]
    change eval₂Hom _ _ (C _) = _
    rw [eval₂Hom_C]
    exact f.commutes r

theorem etale_chart [Finite ι] [IsNoetherianRing R] [Algebra.FiniteType ℂ S]
    (f : R →ₐ[ℂ] S) (p : S →ₐ[ℂ] ℂ) (h : Lifts f.toRingHom (algebraMap ℂ R))
    (hy : Coordinates f.toRingHom p.toRingHom y) :
    ∃ s : S, p s ≠ 0 ∧ ((algebraMap S (Localization.Away s)).comp
      (eval₂Hom f.toRingHom y)).Etale := by
  apply exists_etaleAway (augmentedMap y f) p
  rw [IsScalarTower.algebraMap_eq ℂ R (MvPolynomial ι R)]
  exact augmented _ _ _ y h hy

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
