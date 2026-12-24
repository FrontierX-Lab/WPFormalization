import Papers.WP.Proof.AlgebraicGeometry.AffineGradedAlgebraEffectiveDescent
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! A graded projective coordinate algebra with a flat descent datum
has a literal projective-scheme recovery over the affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

private theorem baseChange_submodule_pow {B : Type} [CommRing B] [Algebra R B]
    (M : Submodule R B) (n : ℕ) :
    (M ^ n).baseChange S = (M.baseChange S) ^ n := by
  let i : B →ₐ[R] S ⊗[R] B := Algebra.TensorProduct.includeRight
  simp only [Submodule.baseChange_eq_span]
  change Submodule.span S ((M ^ n).map i.toLinearMap : Set (S ⊗[R] B)) =
    (Submodule.span S (M.map i.toLinearMap : Set (S ⊗[R] B))) ^ n
  rw [Submodule.map_pow, Submodule.pow_eq_span_pow_set, Submodule.span_span_of_tower,
    Submodule.span_pow]

variable (D : AffineAlgebraDescentDatum R S A)
  (G : ℕ → Submodule S A) [GradedAlgebra G]

private abbrev Bgrade (n : ℕ) := D.invariantGrade G n

variable (hD : ∀ n ⦃a : A⦄, a ∈ G n →
  D.coaction a ∈ ((G n).restrictScalars R).baseChange S)

include hD in
private theorem recovery_map_degree [Module.Flat R S] (n : ℕ) :
    ((Bgrade D G n).baseChange S).map D.effective.toLinearMap = G n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (D.effective_mem_invariantGrade G hD n y).mpr hy
  · intro hx
    exact ⟨D.effective.symm x,
      (D.effective_mem_invariantGrade G hD n _).mp ((D.effective.apply_symm_apply x).symm ▸ hx),
      D.effective.apply_symm_apply x⟩

include hD in
/-- Generation in degree one descends from the original cover algebra by
faithfully flat reflection of the actual graded submodules. -/
theorem invariantGrade_eq_degreeOne_pow [Module.FaithfullyFlat R S]
    (hGen : ∀ n, G n = G 1 ^ n) (n : ℕ) :
    Bgrade D G n = Bgrade D G 1 ^ n := by
  apply Submodule.baseChange_injective (A := S)
  rw [baseChange_submodule_pow]
  apply Submodule.map_injective_of_injective (f := D.effective.toLinearMap) D.effective.injective
  have hp := Submodule.map_pow ((Bgrade D G 1).baseChange S) D.effective.toAlgHom n
  change (((Bgrade D G 1).baseChange S) ^ n).map D.effective.toLinearMap =
    (((Bgrade D G 1).baseChange S).map D.effective.toLinearMap) ^ n at hp
  rw [recovery_map_degree D G hD n, hp, recovery_map_degree D G hD 1, hGen n]

include hD in
/-- The degree-zero part consists of coefficients after descending the
same faithfully flat graded algebra. -/
theorem invariantGrade_zero_eq_one [Module.FaithfullyFlat R S] (hZero : G 0 = 1) :
    Bgrade D G 0 = 1 := by
  apply Submodule.baseChange_injective (A := S)
  apply Submodule.map_injective_of_injective (f := D.effective.toLinearMap) D.effective.injective
  rw [recovery_map_degree D G hD 0, hZero]
  have hb := baseChange_submodule_pow (S := S) (Bgrade D G 0) 0
  simp only [pow_zero] at hb
  rw [hb]
  ext x
  constructor
  · intro hx
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp hx
    exact ⟨algebraMap S _ s, Submodule.mem_one.mpr ⟨s, rfl⟩, D.effective.commutes s⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp hz
    exact Submodule.mem_one.mpr ⟨s, (D.effective.commutes s).symm⟩

section AnyDegree

variable [Module.Flat R S]

/-- The same invariant Proj recovers the original graded projective scheme
along the affine change of coefficients for arbitrary grading. -/
def invariantProjPullbackIso_allDegrees :
    letI := D.invariantGradedAlgebra G hD
    pullback (gradedProjToCoefficients (Bgrade D G))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅ Proj G := by
  letI := D.invariantGradedAlgebra G hD
  let h := gradedProjScalarChange_isPullback_allDegrees (S := S) (Bgrade D G)
  exact h.isoPullback.symm ≪≫ projectiveIsoOfDegreeAgreement D.effective.toRingEquiv
    (D.effective_mem_invariantGrade G hD)

/-- The all-degree recovery is over the actual given coefficient morphism. -/
theorem invariantProjPullbackIso_allDegrees_over :
    letI := D.invariantGradedAlgebra G hD
    (D.invariantProjPullbackIso_allDegrees G hD).hom ≫ gradedProjToCoefficients G =
      pullback.snd (gradedProjToCoefficients (Bgrade D G))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let := D.invariantGradedAlgebra G hD
  let h := gradedProjScalarChange_isPullback_allDegrees (S := S) (Bgrade D G)
  change (h.isoPullback.inv ≫ (projectiveIsoOfDegreeAgreement D.effective.toRingEquiv
    (D.effective_mem_invariantGrade G hD)).hom) ≫ gradedProjToCoefficients G = _
  rw [Category.assoc, gradedProjAlgebraEquiv_over D.effective (D.effective_mem_invariantGrade G hD)]
  exact h.isoPullback_inv_snd

end AnyDegree

section Projective

variable [Module.FaithfullyFlat R S]

/-- The projective spectrum of the actual descended invariant graded
algebra recovers the original projective spectrum over the given
faithfully flat cover. -/
def invariantProjPullbackIso (hGen : ∀ n, G n = G 1 ^ n) :
    letI := D.invariantGradedAlgebra G hD
    pullback (gradedProjToCoefficients (Bgrade D G))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅ Proj G := by
  letI := D.invariantGradedAlgebra G hD
  let h := gradedProjScalarChange_isPullback (S := S) (Bgrade D G)
    (D.invariantGrade_eq_degreeOne_pow G hD hGen)
  exact h.isoPullback.symm ≪≫ projectiveIsoOfDegreeAgreement D.effective.toRingEquiv
    (D.effective_mem_invariantGrade G hD)

/-- The recovery commutes with the given morphism to the coefficient
scheme of the original projective family. -/
theorem invariantProjPullbackIso_over (hGen : ∀ n, G n = G 1 ^ n) :
    letI := D.invariantGradedAlgebra G hD
    (D.invariantProjPullbackIso G hD hGen).hom ≫ gradedProjToCoefficients G =
      pullback.snd (gradedProjToCoefficients (Bgrade D G))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let := D.invariantGradedAlgebra G hD
  let h := gradedProjScalarChange_isPullback (S := S) (Bgrade D G)
    (D.invariantGrade_eq_degreeOne_pow G hD hGen)
  change (h.isoPullback.inv ≫ (projectiveIsoOfDegreeAgreement D.effective.toRingEquiv
    (D.effective_mem_invariantGrade G hD)).hom) ≫ gradedProjToCoefficients G = _
  rw [Category.assoc, gradedProjAlgebraEquiv_over D.effective (D.effective_mem_invariantGrade G hD)]
  exact h.isoPullback_inv_snd

end Projective

end WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  (D : Datum (R := R) (S := S) (A := A)) (G : ℕ → Submodule S A) [GradedAlgebra G]

omit [GradedAlgebra G] in
/-- A normalized affine Čech transition preserving the actual graded
components induces the graded coaction on the same cover algebra. -/
theorem Datum.coaction_grade
    (hT : ∀ n ⦃z : S ⊗[R] A⦄, z ∈ ((G n).restrictScalars R).baseChange S →
      D.transition z ∈ ((G n).restrictScalars R).baseChange S)
    (n : ℕ) {a : A} (ha : a ∈ G n) :
    D.toDescent.coaction a ∈ ((G n).restrictScalars R).baseChange S := by
  change D.transition (1 ⊗ₜ[R] a) ∈ ((G n).restrictScalars R).baseChange S
  exact hT n (Submodule.tmul_mem_baseChange_of_mem _ ha)

end WP.AlgebraicGeometry.AffineDescent.AffineCech
