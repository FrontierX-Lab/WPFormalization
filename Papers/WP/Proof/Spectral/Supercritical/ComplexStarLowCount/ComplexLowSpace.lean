import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexMatrixSpectrum

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix
open scoped InnerProductSpace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- All actual eigen-coordinates at or below the closed threshold. -/
def complexLowExtend {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ) :
    ({i : n // hA.eigenvalues i ≤ u} → ℂ) →ₗ[ℂ] EuclideanSpace ℂ n := by
  classical
  exact {
    toFun := fun c => WithLp.toLp 2 (fun i => if hi : hA.eigenvalues i ≤ u then c ⟨i, hi⟩ else 0)
    map_add' := by
      intro c d
      apply PiLp.ext
      intro i
      by_cases hi : hA.eigenvalues i ≤ u <;> simp [hi]
    map_smul' := by
      intro r c
      apply PiLp.ext
      intro i
      by_cases hi : hA.eigenvalues i ≤ u <;> simp [hi] }

def complexLowSynthesis {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ) :
    ({i : n // hA.eigenvalues i ≤ u} → ℂ) →ₗ[ℂ] EuclideanSpace ℂ n :=
  hA.eigenvectorBasis.repr.symm.toLinearMap.comp (complexLowExtend hA u)

lemma complexLowSynthesis_coordinates {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ)
    (c : {i : n // hA.eigenvalues i ≤ u} → ℂ) (i : n) :
    hA.eigenvectorBasis.repr (complexLowSynthesis hA u c) i =
      if hi : hA.eigenvalues i ≤ u then c ⟨i, hi⟩ else 0 := by
  change hA.eigenvectorBasis.repr (hA.eigenvectorBasis.repr.symm (complexLowExtend hA u c)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma complexLowSynthesis_injective {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ) :
    Function.Injective (complexLowSynthesis hA u) := by
  classical
  intro c d he
  funext i
  have hh := congrArg (fun x => hA.eigenvectorBasis.repr x i.val) he
  simpa only [complexLowSynthesis_coordinates, dite_eq_left i.property] using hh

lemma complexLowSynthesis_energy_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ)
    (c : {i : n // hA.eigenvalues i ≤ u} → ℂ) :
    (inner ℂ (complexLowSynthesis hA u c)
      (Matrix.toEuclideanLin A (complexLowSynthesis hA u c))).re ≤
      u * ‖complexLowSynthesis hA u c‖ ^ 2 := by
  classical
  rw [complex_matrix_energy_coordinates hA, complex_matrix_norm_coordinates hA, mul_sum]
  apply sum_le_sum
  intro i _
  rw [complexLowSynthesis_coordinates]
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp

lemma complex_high_coordinates_energy_gt {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (q : ℝ) (y : EuclideanSpace ℂ n) (hy : y ≠ 0)
    (hzero : ∀ i : n, hA.eigenvalues i ≤ q → hA.eigenvectorBasis.repr y i = 0) :
    q * ‖y‖ ^ 2 < (inner ℂ y (Matrix.toEuclideanLin A y)).re := by
  classical
  have hsome : ∃ i : n, hA.eigenvectorBasis.repr y i ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : hA.eigenvectorBasis.repr y = 0 := PiLp.ext hn
    exact hy (hA.eigenvectorBasis.repr.injective
      (hz.trans (hA.eigenvectorBasis.repr.map_zero).symm))
  have hnonneg (i : n) :
      0 ≤ (hA.eigenvalues i - q) * ‖hA.eigenvectorBasis.repr y i‖ ^ 2 := by
    by_cases hi : hA.eigenvalues i ≤ q
    · rw [hzero i hi]; simp
    · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) (sq_nonneg _)
  obtain ⟨i, hi⟩ := hsome
  have hiq : q < hA.eigenvalues i := by
    by_contra hn
    exact hi (hzero i (le_of_not_gt hn))
  have hp : 0 < ∑ j : n, (hA.eigenvalues j - q) * ‖hA.eigenvectorBasis.repr y j‖ ^ 2 := by
    apply sum_pos'
    · intro j _; exact hnonneg j
    · exact ⟨i, mem_univ _, mul_pos (sub_pos.mpr hiq)
        (pow_pos (norm_pos_iff.mpr hi) 2)⟩
  rw [complex_matrix_energy_coordinates hA, complex_matrix_norm_coordinates hA, mul_sum]
  simp_rw [sub_mul] at hp
  rw [sum_sub_distrib] at hp
  linarith

/-- Any complex low-Rayleigh space has the actual spectral multiplicity bound. -/
theorem complex_low_subspace_dimension {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (u : ℝ) (V : Submodule ℂ (EuclideanSpace ℂ n))
    (hV : ∀ x ∈ V, (inner ℂ x (Matrix.toEuclideanLin A x)).re ≤ u * ‖x‖ ^ 2) :
    Module.finrank ℂ V ≤ (univ.filter fun i => hA.eigenvalues i ≤ u).card := by
  classical
  let J : V →ₗ[ℂ] ({i : n // hA.eigenvalues i ≤ u} → ℂ) := {
    toFun := fun x i => hA.eigenvectorBasis.repr x.val i.val
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    by_contra hn
    have hz (i : n) (hi : hA.eigenvalues i ≤ u) :
        hA.eigenvectorBasis.repr x.val i = 0 := congrFun hx ⟨i, hi⟩
    exact (not_lt_of_ge (hV x.val x.property))
      (complex_high_coordinates_energy_gt hA u x.val hn hz)
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Fintype.card_subtype] using hd

/-- The bound is attained by the entire complex low spectral subspace. -/
theorem complex_low_subspace_attains {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ n),
      Module.finrank ℂ V = (univ.filter fun i => hA.eigenvalues i ≤ u).card ∧
      ∀ x ∈ V, (inner ℂ x (Matrix.toEuclideanLin A x)).re ≤ u * ‖x‖ ^ 2 := by
  classical
  refine ⟨LinearMap.range (complexLowSynthesis hA u), ?_, ?_⟩
  · simpa [Fintype.card_subtype] using
      LinearMap.finrank_range_of_inj (complexLowSynthesis_injective hA u)
  · rintro x ⟨c, rfl⟩
    exact complexLowSynthesis_energy_le hA u c

end WP.V5.Spectral.ComplexStar
