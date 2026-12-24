import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarRepresentative

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix SupercriticalStar
open scoped InnerProductSpace
variable {n : ℕ}

/-- Add the literal constant mode to the original constants-quotient representative. -/
def complexFullStarMap (m0 : ℝ) (m : Fin n → ℝ) :
    (EuclideanSpace ℂ (Fin n) × ℂ) →ₗ[ℂ] (Option (Fin n) → ℂ) where
  toFun x v := complexStarRepresentative m0 m x.1 v + x.2
  map_add' x y := by
    ext v
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    ring
  map_smul' r x := by
    ext v
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_add]

lemma complexStarEnergy_add_constant (κ : Fin n → ℝ) (a : Option (Fin n) → ℂ) (c : ℂ) :
    complexStarEnergy κ (fun v => a v + c) = complexStarEnergy κ a := by
  unfold complexStarEnergy
  apply sum_congr rfl
  intro i _
  rw [add_sub_add_right_eq_sub]

lemma complexFullStarMap_energy (m0 : ℝ) (m κ : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (x : EuclideanSpace ℂ (Fin n) × ℂ) :
    complexStarEnergy κ (complexFullStarMap m0 m x) =
      (inner ℂ x.1 (Matrix.toEuclideanLin (complexMatrix (starMatrix m0 m κ)) x.1)).re := by
  change complexStarEnergy κ (fun v => complexStarRepresentative m0 m x.1 v + x.2) = _
  rw [complexStarEnergy_add_constant, complexStarRepresentative_energy m0 m κ hm]

lemma complexFullStarMap_mass (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (x : EuclideanSpace ℂ (Fin n) × ℂ) :
    complexStarMass m0 m (complexFullStarMap m0 m x) =
      ‖x.1‖ ^ 2 + totalMass m0 m * ‖x.2‖ ^ 2 := by
  rw [complexStarMass_parts]
  change starMass m0 m (fun v => (complexStarRepresentative m0 m x.1 v + x.2).re) +
    starMass m0 m (fun v => (complexStarRepresentative m0 m x.1 v + x.2).im) = _
  simp_rw [Complex.add_re, Complex.add_im, complexStarRepresentative_re,
    complexStarRepresentative_im]
  rw [starMass_add_constant, starMass_add_constant,
    starRepresentative_mean_zero m0 m h0 (fun i => (hm i).le),
    starRepresentative_mean_zero m0 m h0 (fun i => (hm i).le),
    starRepresentative_mass m0 m h0 hm, starRepresentative_mass m0 m h0 hm]
  rw [complex_norm_real_imag x.1, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma complexFullStarMap_injective (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) : Function.Injective (complexFullStarMap m0 m) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hh := complexFullStarMap_mass m0 m h0 hm x
  rw [hx] at hh
  have hz : ‖x.1‖ ^ 2 + totalMass m0 m * ‖x.2‖ ^ 2 = 0 := by
    simpa [complexStarMass] using hh.symm
  have hM := totalMass_pos m0 m h0 (fun i => (hm i).le)
  have hx1 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
  have hx2 : ‖x.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hx1)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hx2))

lemma complexFullStarMap_surjective (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) : Function.Surjective (complexFullStarMap m0 m) := by
  intro a
  let c : ℂ := ((m0 : ℂ) * a none + ∑ i, (m i : ℂ) * a (some i)) / totalMass m0 m
  have hM : (totalMass m0 m : ℂ) ≠ 0 := by
    exact_mod_cast (totalMass_pos m0 m h0 (fun i => (hm i).le)).ne'
  have hcenter : (m0 : ℂ) * (a none - c) +
      ∑ i, (m i : ℂ) * (a (some i) - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp [c]
    field_simp [hM]
    dsimp [totalMass]
    push_cast
    ring
  obtain ⟨x, hx⟩ := complexStarRepresentative_exhausts_meanZero m0 m h0 hm
    (fun v => a v - c) hcenter
  refine ⟨(x, c), ?_⟩
  ext v
  change complexStarRepresentative m0 m x v + c = a v
  rw [hx]
  exact sub_add_cancel _ _

/-- A genuine complex-linear identification of the full physical star, not a
mean-zero hypothesis on a later caller's image. -/
def complexFullStarEquiv (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) :
    (EuclideanSpace ℂ (Fin n) × ℂ) ≃ₗ[ℂ] (Option (Fin n) → ℂ) :=
  LinearEquiv.ofBijective (complexFullStarMap m0 m)
    ⟨complexFullStarMap_injective m0 m h0 hm, complexFullStarMap_surjective m0 m h0 hm⟩

end WP.V5.Spectral.ComplexStar
