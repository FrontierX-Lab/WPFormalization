import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricAlgebraGrading

/-! The homogeneous symmetric presentation sends the actual restriction of coefficients
and module sections to a graded ring map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open WP.Geometry

namespace WP.AlgebraicGeometry

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [AddCommMonoid P] [Module T P]

/-- Coefficients and original module generators determine a homomorphism from this
actual presentation of the symmetric algebra. -/
theorem symmetricPresentationRingHom_ext {f g : SymmetricPresentation R M →+* T}
    (hCoeff : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hGen : ∀ m : M, f (symmetricPresentationGenerator R M m) = g (symmetricPresentationGenerator R M m)) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  exact MvPolynomial.ringHom_ext hCoeff hGen

private def polynomialSemilinear (f : R →+* S) (l : M →ₛₗ[f] N) :
    MvPolynomial M R →+* SymmetricPresentation S N :=
  MvPolynomial.eval₂Hom ((algebraMap S (SymmetricPresentation S N)).comp f)
    (fun m => symmetricPresentationGenerator S N (l m))

private theorem polynomialSemilinear_X (f : R →+* S) (l : M →ₛₗ[f] N) (m : M) :
    polynomialSemilinear f l (MvPolynomial.X m) = symmetricPresentationGenerator S N (l m) :=
  MvPolynomial.eval₂Hom_X' _ _ m

private theorem polynomialSemilinear_C (f : R →+* S) (l : M →ₛₗ[f] N) (r : R) :
    polynomialSemilinear f l (MvPolynomial.C r) = algebraMap S _ (f r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem semilinear_mem_ker (f : R →+* S) (l : M →ₛₗ[f] N) :
    symmetricLinearityIdeal R M ≤ RingHom.ker (polynomialSemilinear f l) := by
  apply Ideal.span_le.mpr
  rintro _ (⟨⟨x, y⟩, rfl⟩ | ⟨⟨r, x⟩, rfl⟩)
  · change polynomialSemilinear f l (MvPolynomial.X (x + y) - (MvPolynomial.X x + MvPolynomial.X y)) = 0
    simp only [map_sub, map_add, polynomialSemilinear_X, sub_self]
  · change polynomialSemilinear f l (MvPolynomial.X (r • x) - MvPolynomial.C r * MvPolynomial.X x) = 0
    simp only [map_sub, map_mul, polynomialSemilinear_X, polynomialSemilinear_C, map_smulₛₗ,
      RingHom.id_apply]
    exact sub_eq_zero.mpr (Algebra.smul_def (f r) (symmetricPresentationGenerator S N (l x)))

/-- The actual symmetric algebra map given by simultaneous coefficient and module restriction. -/
def symmetricPresentationSemilinear (f : R →+* S) (l : M →ₛₗ[f] N) :
    SymmetricPresentation R M →+* SymmetricPresentation S N :=
  Ideal.Quotient.lift _ (polynomialSemilinear f l) (fun _ hx => semilinear_mem_ker f l hx)

@[simp]
theorem symmetricPresentationSemilinear_coeff (f : R →+* S) (l : M →ₛₗ[f] N) (r : R) :
    symmetricPresentationSemilinear f l (algebraMap R _ r) = algebraMap S _ (f r) := by
  change polynomialSemilinear f l (MvPolynomial.C r) = _
  exact MvPolynomial.eval₂Hom_C _ _ r

@[simp]
theorem symmetricPresentationSemilinear_generator (f : R →+* S) (l : M →ₛₗ[f] N) (m : M) :
    symmetricPresentationSemilinear f l (symmetricPresentationGenerator R M m) =
      symmetricPresentationGenerator S N (l m) := by
  change polynomialSemilinear f l (MvPolynomial.X m) = _
  exact MvPolynomial.eval₂Hom_X' _ _ m

/-- Every actual homogeneous degree is preserved under the semilinear restriction. -/
theorem symmetricPresentationSemilinear_mem (f : R →+* S) (l : M →ₛₗ[f] N)
    (i : ℕ) {x : SymmetricPresentation R M} (hx : x ∈ symmetricPresentationGrading R M i) :
    symmetricPresentationSemilinear f l x ∈ symmetricPresentationGrading S N i := by
  let G := symmetricPresentationGrading R M
  let H := symmetricPresentationGrading S N
  let : GradedAlgebra G := symmetricPresentation_gradedAlgebra R M
  let : GradedAlgebra H := symmetricPresentation_gradedAlgebra S N
  let F := symmetricPresentationSemilinear f l
  change x ∈ G i at hx
  change F x ∈ H i
  have hOne : ∀ x ∈ G 1, F x ∈ H 1 := by
    intro x hx
    have hG : G 1 = LinearMap.range (symmetricPresentationGenerator R M) := symmetricPresentation_degreeOne R M
    have hH : H 1 = LinearMap.range (symmetricPresentationGenerator S N) := symmetricPresentation_degreeOne S N
    rw [hG] at hx
    obtain ⟨m, rfl⟩ := hx
    rw [hH]
    exact ⟨l m, (symmetricPresentationSemilinear_generator f l m).symm⟩
  have hGen : G i = G 1 ^ i := polynomialQuotient_component_pow (symmetricLinearityIdeal R M) i
  rw [hGen] at hx
  clear hGen
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    change symmetricPresentationSemilinear f l (algebraMap R _ r) ∈ H 0
    rw [symmetricPresentationSemilinear_coeff]
    exact SetLike.algebraMap_mem_graded H _
  | add x y i _ _ hx hy => rw [map_add]; exact (H i).add_mem hx hy
  | mem_mul a ha i x _ hx =>
    rw [map_mul]
    simpa only [Nat.add_comm] using SetLike.mul_mem_graded (hOne a ha) hx

@[simp]
theorem symmetricPresentationSemilinear_id :
    symmetricPresentationSemilinear (RingHom.id R) (LinearMap.id : M →ₗ[R] M) = RingHom.id _ := by
  apply symmetricPresentationRingHom_ext
  · simp only [symmetricPresentationSemilinear_coeff, RingHom.id_apply, implies_true]
  · simp only [symmetricPresentationSemilinear_generator, LinearMap.id_apply, RingHom.id_apply, implies_true]

/-- Composing restrictions composes the actual symmetric-algebra homomorphisms. -/
theorem symmetricPresentationSemilinear_comp (f : R →+* S) (g : S →+* T)
    (l : M →ₛₗ[f] N) (k : N →ₛₗ[g] P) [RingHomCompTriple f g (g.comp f)] :
    symmetricPresentationSemilinear (g.comp f) (k.comp l) =
      (symmetricPresentationSemilinear g k).comp (symmetricPresentationSemilinear f l) := by
  apply symmetricPresentationRingHom_ext
  · simp only [symmetricPresentationSemilinear_coeff, RingHom.comp_apply, implies_true]
  · simp only [symmetricPresentationSemilinear_generator, LinearMap.comp_apply, RingHom.comp_apply, implies_true]

end WP.AlgebraicGeometry
