import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexRealParts

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix SupercriticalStar
open scoped InnerProductSpace
variable {n : ℕ}

/-- Physical complex mass on ALL vertices, including the root. -/
def complexStarMass (m0 : ℝ) (m : Fin n → ℝ) (a : Option (Fin n) → ℂ) : ℝ :=
  m0 * ‖a none‖ ^ 2 + ∑ i, m i * ‖a (some i)‖ ^ 2

/-- Physical complex energy with the original complete collar conductances. -/
def complexStarEnergy (κ : Fin n → ℝ) (a : Option (Fin n) → ℂ) : ℝ :=
  ∑ i, κ i * ‖a (some i) - a none‖ ^ 2

lemma complexStarMass_parts (m0 : ℝ) (m : Fin n → ℝ) (a : Option (Fin n) → ℂ) :
    complexStarMass m0 m a = starMass m0 m (fun v => (a v).re) +
      starMass m0 m (fun v => (a v).im) := by
  unfold complexStarMass starMass
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [mul_add, sum_add_distrib, pow_two]
  ring

lemma complexStarEnergy_parts (κ : Fin n → ℝ) (a : Option (Fin n) → ℂ) :
    complexStarEnergy κ a = starEnergy κ (fun v => (a v).re) +
      starEnergy κ (fun v => (a v).im) := by
  unfold complexStarEnergy starEnergy
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, pow_two, mul_add, sum_add_distrib]

/-- The scalar extension of the ORIGINAL full-vertex real representative. -/
def complexStarRepresentative (m0 : ℝ) (m : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Option (Fin n) → ℂ) where
  toFun x v := ∑ i, (starRepresentative m0 m (EuclideanSpace.basisFun (Fin n) ℝ i) v : ℂ) * x i
  map_add' x y := by
    ext v
    simp only [PiLp.add_apply, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r x := by
    ext v
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

lemma starRepresentative_basis_expansion (m0 : ℝ) (m : Fin n → ℝ)
    (x : LeafSpace n) (v : Option (Fin n)) :
    starRepresentative m0 m x v =
      ∑ i, starRepresentative m0 m (EuclideanSpace.basisFun (Fin n) ℝ i) v * x i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hh := congrArg (fun y => starRepresentativeLinear m0 m y v) (b.sum_repr x)
  simpa [b, starRepresentativeLinear, map_sum, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, mul_comm] using hh.symm

lemma complexStarRepresentative_re (m0 : ℝ) (m : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (v : Option (Fin n)) :
    (complexStarRepresentative m0 m x v).re = starRepresentative m0 m (realCoordinates x) v := by
  rw [starRepresentative_basis_expansion]
  change (∑ i, (_ : ℂ) * x i).re = ∑ i, _ * (x i).re
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma complexStarRepresentative_im (m0 : ℝ) (m : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (v : Option (Fin n)) :
    (complexStarRepresentative m0 m x v).im = starRepresentative m0 m (imagCoordinates x) v := by
  rw [starRepresentative_basis_expansion]
  change (∑ i, (_ : ℂ) * x i).im = ∑ i, _ * (x i).im
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]

lemma complexStarRepresentative_mean_zero (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 ≤ m i) (x : EuclideanSpace ℂ (Fin n)) :
    (m0 : ℂ) * complexStarRepresentative m0 m x none +
      ∑ i, (m i : ℂ) * complexStarRepresentative m0 m x (some i) = 0 := by
  apply Complex.ext
  · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, complexStarRepresentative_re, Complex.zero_re] using
      starRepresentative_mean_zero m0 m h0 hm (realCoordinates x)
  · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.im_sum, complexStarRepresentative_im, Complex.zero_im] using
      starRepresentative_mean_zero m0 m h0 hm (imagCoordinates x)

lemma complexStarRepresentative_mass (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (x : EuclideanSpace ℂ (Fin n)) :
    complexStarMass m0 m (complexStarRepresentative m0 m x) = ‖x‖ ^ 2 := by
  rw [complexStarMass_parts]
  simp_rw [complexStarRepresentative_re, complexStarRepresentative_im]
  rw [starRepresentative_mass m0 m h0 hm, starRepresentative_mass m0 m h0 hm,
    ← complex_norm_real_imag]

lemma complexStarRepresentative_energy (m0 : ℝ) (m κ : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (x : EuclideanSpace ℂ (Fin n)) :
    complexStarEnergy κ (complexStarRepresentative m0 m x) =
      (inner ℂ x (Matrix.toEuclideanLin (complexMatrix (starMatrix m0 m κ)) x)).re := by
  rw [complexStarEnergy_parts]
  simp_rw [complexStarRepresentative_re, complexStarRepresentative_im]
  rw [starRepresentative_energy m0 m κ hm, starRepresentative_energy m0 m κ hm,
    complex_matrix_energy_real_imag]

lemma complexStarRepresentative_injective (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) : Function.Injective (complexStarRepresentative m0 m) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hh := complexStarRepresentative_mass m0 m h0 hm x
  rw [hx] at hh
  have hz : ‖x‖ ^ 2 = 0 := by simpa [complexStarMass] using hh.symm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Every complex weighted-mean-zero full-vertex vector is represented. -/
theorem complexStarRepresentative_exhausts_meanZero (m0 : ℝ) (m : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (a : Option (Fin n) → ℂ)
    (ha : (m0 : ℂ) * a none + ∑ i, (m i : ℂ) * a (some i) = 0) :
    ∃ x : EuclideanSpace ℂ (Fin n), complexStarRepresentative m0 m x = a := by
  have hre := congrArg Complex.re ha
  have him := congrArg Complex.im ha
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum, Complex.zero_im] at him
  obtain ⟨xr, hr⟩ := starRepresentative_exhausts_meanZero m0 m h0 hm (fun v => (a v).re) hre
  obtain ⟨xi, hi⟩ := starRepresentative_exhausts_meanZero m0 m h0 hm (fun v => (a v).im) him
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => (xr i : ℂ) + (xi i : ℂ) * Complex.I)
  have hxr : realCoordinates x = xr := by ext i; simp [realCoordinates, x]
  have hxi : imagCoordinates x = xi := by ext i; simp [imagCoordinates, x]
  refine ⟨x, ?_⟩
  funext v
  apply Complex.ext
  · rw [complexStarRepresentative_re, hxr, hr]
  · rw [complexStarRepresentative_im, hxi, hi]

end WP.V5.Spectral.ComplexStar
