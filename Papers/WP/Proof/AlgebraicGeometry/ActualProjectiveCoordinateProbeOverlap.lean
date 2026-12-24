import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbe

/-! Affine coordinate evaluation agrees on the actual intersections of
homogeneous projective basic opens. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {K A R : Type} [CommRing K] [CommRing A] [CommRing R] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedRing G] (ψ : A →+* R)

private theorem homogeneousCoordinateRingHom_mk_spec (a : A) (ha : IsUnit (ψ a))
    {d : ℕ} (haG : a ∈ G d) (n : ℕ) (p : A) (hp : p ∈ G (n • d)) (r : R) :
    homogeneousCoordinateRingHom ψ G a ha (Away.mk G haG n p hp) = r ↔
      ψ p = ψ a ^ n * r := by
  simp only [homogeneousCoordinateRingHom, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.lift_mk'_spec]
  change ψ p = ψ (a ^ n) * r ↔ _
  rw [map_pow]

private theorem homogeneousCoordinateRingHom_to_product (a b : A) (x : A) (hx : x = a * b)
    {d e : ℕ} (ha : a ∈ G d) (hb : b ∈ G e) (hψa : IsUnit (ψ a)) (hψb : IsUnit (ψ b)) :
    (homogeneousCoordinateRingHom ψ G x (by rw [hx, map_mul]; exact hψa.mul hψb)).comp
        (awayMap G hb hx) = homogeneousCoordinateRingHom ψ G a hψa := by
  have hψx : IsUnit (ψ x) := by rw [hx, map_mul]; exact hψa.mul hψb
  ext z : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective G ha z
  rw [RingHom.comp_apply, awayMap_mk]
  let r := homogeneousCoordinateRingHom ψ G a hψa (Away.mk G ha n p hp)
  have h := (homogeneousCoordinateRingHom_mk_spec G ψ a hψa ha n p hp r).mp rfl
  apply (homogeneousCoordinateRingHom_mk_spec G ψ x hψx
    (hx ▸ SetLike.mul_mem_graded ha hb) n (p * b ^ n) _ r).mpr
  rw [hx, map_mul, map_mul, map_pow, mul_pow, h]
  ring

/-- The original affine probe into a homogeneous basic open. -/
def homogeneousCoordinateProbe (a : A) {d : ℕ} (ha : a ∈ G d) (hd : 0 < d)
    (hψ : IsUnit (ψ a)) : Spec (CommRingCat.of R) ⟶ Proj G :=
  Spec.map (CommRingCat.ofHom (homogeneousCoordinateRingHom ψ G a hψ)) ≫ Proj.awayι G a ha hd

private theorem homogeneousCoordinateProbe_to_product
    (a b x : A) (hx : x = a * b) {d e : ℕ} (ha : a ∈ G d) (hb : b ∈ G e)
    (hd : 0 < d) (hψa : IsUnit (ψ a)) (hψb : IsUnit (ψ b)) :
    homogeneousCoordinateProbe G ψ a ha hd hψa =
      homogeneousCoordinateProbe G ψ x (hx ▸ SetLike.mul_mem_graded ha hb)
        (hd.trans_le (Nat.le_add_right d e)) (by rw [hx, map_mul]; exact hψa.mul hψb) := by
  unfold homogeneousCoordinateProbe
  rw [← Proj.SpecMap_awayMap_awayι (𝒜 := G) ha hd hb hx, ← Category.assoc,
    ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (homogeneousCoordinateRingHom_to_product G ψ a b x hx ha hb hψa hψb).symm

/-- Two invertible evaluated homogeneous coordinates yield the same whole
morphism to the original projective scheme. -/
theorem homogeneousCoordinateProbe_overlap (a b : A) {d e : ℕ}
    (ha : a ∈ G d) (hb : b ∈ G e) (hd : 0 < d) (he : 0 < e)
    (hψa : IsUnit (ψ a)) (hψb : IsUnit (ψ b)) :
    homogeneousCoordinateProbe G ψ a ha hd hψa =
      homogeneousCoordinateProbe G ψ b hb he hψb := by
  let x := a * b
  have h₁ := homogeneousCoordinateProbe_to_product G ψ a b x rfl ha hb hd hψa hψb
  have h₂ := homogeneousCoordinateProbe_to_product G ψ b a x (mul_comm a b) hb ha he hψb hψa
  rw [h₁, h₂]
  unfold homogeneousCoordinateProbe
  congr 1

attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousCoordinateProbe_graded_map {σ : Type} (φ : K →+* R)
    (f : MvPolynomial.homogeneousSubmodule σ K →+*ᵍ G)
    (hf : HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ K)).map f)
    (hφ : ∀ k, ψ (f (MvPolynomial.C k)) = φ k)
    (i : σ) (hi : IsUnit (ψ (f (MvPolynomial.X i)))) :
    homogeneousCoordinateProbe G ψ (f (MvPolynomial.X i))
        (f.map_mem (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one hi ≫ Proj.map f hf =
      projectiveCoordinateProbe φ (fun j => ψ (f (MvPolynomial.X j))) i hi :=
  projectiveCoordinateProbe_graded_map φ G f hf ψ hφ i hi

end WP.AlgebraicGeometry
