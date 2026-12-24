import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! Maps from an affine scheme to a fixed projective coordinate chart.
Unit rescaling identifies the entire maps on the original Proj. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {K R σ : Type} [CommRing K] [CommRing R]
variable (φ : K →+* R)

private theorem eval₂Hom_homogeneous_mul (k : R) (x : σ → R)
    {n : ℕ} (p : MvPolynomial σ K) (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂Hom φ (fun i => k * x i) p = k ^ n * MvPolynomial.eval₂Hom φ x p := by
  classical
  calc
    _ = ∑ d ∈ p.support, MvPolynomial.eval₂Hom φ (fun i => k * x i)
        (MvPolynomial.monomial d (p.coeff d)) := by
      rw [← map_sum, p.support_sum_monomial_coeff]
    _ = ∑ d ∈ p.support, k ^ n *
        MvPolynomial.eval₂Hom φ x (MvPolynomial.monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← map_sum, p.support_sum_monomial_coeff]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grade := MvPolynomial.homogeneousSubmodule σ K

private theorem coordinateDegree (i : σ) : (MvPolynomial.X i : MvPolynomial σ K) ∈ grade 1 :=
  MvPolynomial.isHomogeneous_X K i

section HomogeneousEvaluation

variable {A : Type} [CommRing A] [Algebra K A] (ψ : A →+* R)
variable (G : ℕ → Submodule K A) [GradedRing G]

private theorem evalHom_powers_unit {a : A} (ha : IsUnit (ψ a)) (y : Submonoid.powers a) :
    IsUnit (ψ y) := by
  obtain ⟨n, hn⟩ := y.property
  rw [← hn, map_pow]
  exact ha.pow n

/-- The degree-zero part of the ordinary localization evaluation. -/
def homogeneousCoordinateRingHom (a : A) (ha : IsUnit (ψ a)) : Away G a →+* R :=
  (IsLocalization.lift (evalHom_powers_unit ψ ha)).comp
    (algebraMap (Away G a) (Localization (Submonoid.powers a)))

theorem homogeneousCoordinateRingHom_mk_iff (a : A) (ha : IsUnit (ψ a))
    (hₐ : a ∈ G 1) (n : ℕ) (p : A) (hp : p ∈ G (n • 1)) (r : R) :
    homogeneousCoordinateRingHom ψ G a ha (Away.mk G hₐ n p hp) = r ↔
      ψ p = ψ a ^ n * r := by
  simp only [homogeneousCoordinateRingHom, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.lift_mk'_spec]
  change ψ p = ψ (a ^ n) * r ↔ _
  rw [map_pow]

end HomogeneousEvaluation

/-- Evaluating a degree-zero fraction on a genuine projective basic open. -/
def projectiveCoordinateRingHom (x : σ → R) (i : σ) (hx : IsUnit (x i)) :
    Away (grade (K := K) (σ := σ)) (MvPolynomial.X i) →+* R :=
  homogeneousCoordinateRingHom (MvPolynomial.eval₂Hom φ x) _ (MvPolynomial.X i)
    (by simpa only [MvPolynomial.eval₂Hom_X'] using hx)

/-- The numerator divided by a power of the chart coordinate has its
unmodified homogeneous evaluation after multiplication by that power. -/
theorem projectiveCoordinateRingHom_mk_iff (x : σ → R) (i : σ) (hx : IsUnit (x i))
    (n : ℕ) (p : MvPolynomial σ K)
    (hp : p ∈ grade (K := K) (σ := σ) (n • 1)) (r : R) :
    projectiveCoordinateRingHom φ x i hx
        (Away.mk _ (coordinateDegree i) n p hp) = r ↔
      MvPolynomial.eval₂Hom φ x p = x i ^ n * r := by
  have hX : IsUnit (MvPolynomial.eval₂Hom φ x (MvPolynomial.X i)) := by
    simpa only [MvPolynomial.eval₂Hom_X'] using hx
  unfold projectiveCoordinateRingHom
  simpa only [MvPolynomial.eval₂Hom_X'] using
    homogeneousCoordinateRingHom_mk_iff (MvPolynomial.eval₂Hom φ x) grade (MvPolynomial.X i)
      hX (coordinateDegree i) n p hp r

/-- A common unit scale disappears from every degree-zero fraction. -/
theorem projectiveCoordinateRingHom_unit_smul (x : σ → R) (i : σ) (hx : IsUnit (x i))
    (k : Rˣ) :
    projectiveCoordinateRingHom φ (fun j => k.val * x j) i (k.isUnit.mul hx) =
      projectiveCoordinateRingHom φ x i hx := by
  ext a : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (coordinateDegree i) a
  let r := projectiveCoordinateRingHom φ x i hx (Away.mk _ (coordinateDegree i) n p hp)
  have h := (projectiveCoordinateRingHom_mk_iff φ x i hx n p hp r).mp rfl
  apply (projectiveCoordinateRingHom_mk_iff φ _ i (k.isUnit.mul hx) n p hp r).mpr
  have hp' : p.IsHomogeneous n := by
    change p.IsHomogeneous (n • (1 : ℕ)) at hp
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using hp
  rw [eval₂Hom_homogeneous_mul φ k.val x p hp', h, mul_pow, mul_assoc]

/-- The actual Proj map represented by the affine tuple in one chart. -/
def projectiveCoordinateProbe (x : σ → R) (i : σ) (hx : IsUnit (x i)) :
    Spec (CommRingCat.of R) ⟶ Proj (grade (K := K) (σ := σ)) :=
  Spec.map (CommRingCat.ofHom (projectiveCoordinateRingHom φ x i hx)) ≫
    Proj.awayι _ (MvPolynomial.X i) (coordinateDegree i) Nat.zero_lt_one

/-- Equality on the actual projective scheme under a common unit scale. -/
theorem projectiveCoordinateProbe_unit_smul (x : σ → R) (i : σ) (hx : IsUnit (x i))
    (k : Rˣ) :
    projectiveCoordinateProbe φ (fun j => k.val * x j) i (k.isUnit.mul hx) =
      projectiveCoordinateProbe φ x i hx := by
  rw [projectiveCoordinateProbe, projectiveCoordinateProbe, projectiveCoordinateRingHom_unit_smul]

section GradedSubstitution

variable {A : Type} [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedRing G]
variable (f : grade (K := K) (σ := σ) →+*ᵍ G)
variable (hf : HomogeneousIdeal.irrelevant G ≤
  (HomogeneousIdeal.irrelevant (grade (K := K) (σ := σ))).map f)

/-- Actual projective composition reads the normalized degree-one coordinates
of the graded substitution, as an equality of whole affine-scheme maps. -/
theorem projectiveCoordinateProbe_graded_map (ψ : A →+* R)
    (hφ : ∀ k, ψ (f (MvPolynomial.C k)) = φ k)
    (i : σ) (hi : IsUnit (ψ (f (MvPolynomial.X i)))) :
    Spec.map (CommRingCat.ofHom (homogeneousCoordinateRingHom ψ G (f (MvPolynomial.X i)) hi)) ≫
        Proj.awayι G (f (MvPolynomial.X i)) (f.map_mem (coordinateDegree i))
          Nat.zero_lt_one ≫ Proj.map f hf =
      projectiveCoordinateProbe φ (fun j => ψ (f (MvPolynomial.X j))) i hi := by
  rw [projectiveCoordinateProbe,
    Proj.awayι_comp_map f hf Nat.zero_lt_one (MvPolynomial.X i) (coordinateDegree i),
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  have hpol : MvPolynomial.eval₂Hom φ (fun j => ψ (f (MvPolynomial.X j))) =
      ψ.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (hφ k).symm
    · intro j
      exact MvPolynomial.eval₂Hom_X' _ _ _
  ext a : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (coordinateDegree i) a
  rw [RingHom.comp_apply, Away.map_mk]
  apply (homogeneousCoordinateRingHom_mk_iff ψ G (f (MvPolynomial.X i)) hi
    (f.map_mem (coordinateDegree i)) n (f p) (f.map_mem hp) _).mpr
  simpa only [hpol, RingHom.comp_apply, GradedRingHom.coe_toRingHom] using
    (projectiveCoordinateRingHom_mk_iff φ (fun j => ψ (f (MvPolynomial.X j))) i hi n p hp _).mp rfl

end GradedSubstitution

end WP.AlgebraicGeometry
