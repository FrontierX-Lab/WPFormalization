import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayDirectLimit
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! A genuine homogeneous coordinate generating all degrees identifies the
projective spectrum with its original affine coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory TensorProduct HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G] {a : A} (ha : a ∈ G 1)

private def coefficientsAway : R →+* Away G a :=
  (fromZeroRingHom G (Submonoid.powers a)).comp (algebraMap R (G 0))

private theorem coefficientsAway_bijective
    (h₀ : Function.Bijective (algebraMap R (G 0)))
    (hG : ∀ n : ℕ, Function.Bijective (homogeneousAwayTransition G ha 0 n (Nat.zero_le n))) :
    Function.Bijective (coefficientsAway G (a := a)) := by
  let of := Module.DirectLimit.of R ℕ (fun n => G n) (homogeneousAwayTransition G ha)
  let E := homogeneousAwayDirectLimitEquiv G ha
  have hE (r : R) : E (of 0 (algebraMap R (G 0) r)) = coefficientsAway G r := by
    rw [homogeneousAwayDirectLimitEquiv_of, homogeneousAwayNumerator_zero]
    rfl
  constructor
  · intro x y hxy
    rw [← hE x, ← hE y] at hxy
    obtain ⟨n, hn, hEq⟩ := Module.DirectLimit.exists_eq_of_of_eq (E.injective hxy)
    exact h₀.1 ((hG n).1 hEq)
  · intro z
    obtain ⟨x, rfl⟩ := E.surjective z
    obtain ⟨n, y, rfl⟩ := Module.DirectLimit.exists_of x
    obtain ⟨w, rfl⟩ := (hG n).2 y
    obtain ⟨r, rfl⟩ := h₀.2 w
    use r
    rw [← hE r]
    apply congrArg E
    exact (Module.DirectLimit.of_f (hij := Nat.zero_le n)).symm

/-- If a degree-one coordinate generates the irrelevant ideal and every
positive component is its corresponding power times a coefficient, the
actual Proj structure map is an isomorphism. -/
theorem gradedProjToCoefficients_isIso_of_single_generator
    (hSpan : (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span {a})
    (h₀ : Function.Bijective (algebraMap R (G 0)))
    (hG : ∀ n : ℕ, Function.Bijective (homogeneousAwayTransition G ha 0 n (Nat.zero_le n))) :
    IsIso (gradedProjToCoefficients G) := by
  let j := Proj.awayι G a ha Nat.zero_lt_one
  have hCover : ∀ x : Proj G, x ∈ j.opensRange := by
    intro x
    change x ∈ (Proj.awayι G a ha Nat.zero_lt_one).opensRange
    rw [Proj.opensRange_awayι]
    change a ∉ x.asHomogeneousIdeal
    intro hx
    have h₁ : Ideal.span {a} ≤ x.asHomogeneousIdeal.toIdeal := Ideal.span_le.mpr (by
      rintro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact hx)
    exact x.not_irrelevant_le (hSpan.trans h₁)
  have hj : IsIso j :=
    (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective j).mpr
      ⟨inferInstance, ⟨fun x => hCover x⟩⟩
  let e := RingEquiv.ofBijective (coefficientsAway G (a := a)) (coefficientsAway_bijective G ha h₀ hG)
  have hMap : IsIso (CommRingCat.ofHom (coefficientsAway G (a := a))) := e.toCommRingCatIso.isIso_hom
  have hw : j ≫ gradedProjToCoefficients G = Spec.map (CommRingCat.ofHom (coefficientsAway G (a := a))) := by
    change j ≫ Proj.toSpecZero G ≫ _ = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hIso : IsIso (j ≫ gradedProjToCoefficients G) := hw.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left j (gradedProjToCoefficients G)

end WP.AlgebraicGeometry
