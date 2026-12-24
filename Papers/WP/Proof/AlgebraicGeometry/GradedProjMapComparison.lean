import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! Comparisons of actual graded algebra maps and their induced projective morphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal

namespace WP.AlgebraicGeometry

/-- Actual Proj maps agree when their graded maps have the same underlying evaluations. -/
theorem gradedProjMap_eq {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] {G : ℕ → Submodule R A} {H : ℕ → Submodule S B}
    [GradedAlgebra G] [GradedAlgebra H] (f g : G →+*ᵍ H)
    (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f)
    (hg : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map g)
    (h : ∀ x, f x = g x) : Proj.map f hf = Proj.map g hg := by
  have he : f = g := GradedRingHom.ext h
  subst g
  rfl

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {G : ℕ → Submodule R A} {H : ℕ → Submodule R B} [GradedAlgebra G] [GradedAlgebra H]

/-- The forward graded map of an actual graded algebra equivalence. -/
def gradedAlgebraEquivMap (e : A ≃ₐ[R] B) (he : ∀ n x, e x ∈ H n ↔ x ∈ G n) : G →+*ᵍ H where
  toRingHom := e.toRingHom
  map_mem := (he _ _).mpr

theorem gradedAlgebraEquivMap_irrelevant (e : A ≃ₐ[R] B) (he : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map (gradedAlgebraEquivMap e he) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn y hy
  have hx : e.symm y ∈ G n := (he n _).mp (by rwa [e.apply_symm_apply])
  have hMap := Ideal.mem_map_of_mem (gradedAlgebraEquivMap e he : A →+* B)
    (HomogeneousIdeal.mem_irrelevant_of_mem G hn hx)
  change e (e.symm y) ∈ _ at hMap
  rwa [e.apply_symm_apply] at hMap

/-- The inverse of the projective isomorphism is the actual contravariant Proj map. -/
theorem gradedProjAlgebraEquiv_inv (e : A ≃ₐ[R] B) (he : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    (projectiveIsoOfDegreeAgreement e.toRingEquiv he).inv =
      Proj.map (gradedAlgebraEquivMap e he) (gradedAlgebraEquivMap_irrelevant e he) := rfl

end WP.AlgebraicGeometry
