import Papers.WP.Proof.Analysis.Painleve.GIKMBaseAlgebraic
import Papers.WP.Proof.Analysis.Painleve.GIKMFamily

/-! The complete original GIKM fixed_algebraic field, on the same actual
family, with every integer rotation and both closed angular boundaries. -/
noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open WP.HigherOrder WP.External.PainleveAnalytic

lemma rotationFactor_norm (k : ℤ) : ‖rotationFactor k‖ = 1 := by
  unfold rotationFactor
  rw [Complex.norm_exp]
  simp

lemma algebraic_monomial_rotation (k : ℤ) (g : ℕ) (t φ : ℝ) (ht : 0 < t) :
    rotationFactor k ^ 2 * polarPower t (φ - 4 * Real.pi * k / 5)
        (1 / 2 - 5 * (g : ℝ) / 2) = polarPower t φ (1 / 2 - 5 * (g : ℝ) / 2) := by
  rw [rotationFactor_square, polarPower_eq_exp t _ _ ht, polarPower_eq_exp t φ _ ht,
    ← Complex.exp_add]
  have he : -Complex.I * ((8 * Real.pi * k / 5 : ℝ) : ℂ) +
      ((1 / 2 - 5 * (g : ℝ) / 2 : ℝ) : ℂ) *
        ((Real.log t : ℂ) + Complex.I * ((φ - 4 * Real.pi * k / 5 : ℝ) : ℂ)) =
      ((1 / 2 - 5 * (g : ℝ) / 2 : ℝ) : ℂ) *
        ((Real.log t : ℂ) + Complex.I * (φ : ℂ)) +
          ((k * ((g : ℤ) - 1) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma algebraicPolynomial_rotation (k : ℤ) (N : ℕ) (t φ : ℝ) (ht : 0 < t) :
    rotationFactor k ^ 2 *
      algebraicPolynomial zeroInstantonCoefficient N t (φ - 4 * Real.pi * k / 5) =
        algebraicPolynomial zeroInstantonCoefficient N t φ := by
  unfold algebraicPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = (zeroInstantonCoefficient g : ℂ) * (rotationFactor k ^ 2 *
        polarPower t (φ - 4 * Real.pi * k / 5) (1 / 2 - 5 * (g : ℝ) / 2)) := by ring
    _ = _ := by rw [algebraic_monomial_rotation k g t φ ht]

/-- Precisely the original fixed_algebraic contract, with the original
coefficient table, same actual family, all integers, and both closed endpoints. -/
theorem family_fixed_algebraic (k : ℤ) (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hεpi : ε < 4 * Real.pi / 5) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t →
      -6 * Real.pi / 5 + 4 * Real.pi * k / 5 + ε ≤ φ →
      φ ≤ 2 * Real.pi / 5 + 4 * Real.pi * k / 5 - ε →
      ‖family k (ray φ t) - algebraicPolynomial zeroInstantonCoefficient N t φ‖ ≤
        C * Real.rpow t (-(5 * (N : ℝ) + 4) / 2) := by
  obtain ⟨C,R,hC,hR,hb⟩ := baseSolution_fixed_algebraic N ε hε hεpi
  refine ⟨C,R,hC,hR,?_⟩
  intro t φ ht hlo hhi
  have ht0 : 0 < t := hR.trans_le ht
  have hh := hb t (φ - 4 * Real.pi * k / 5) ht (by linarith) (by linarith)
  have hu : family k (ray φ t) =
      rotationFactor k ^ 2 * baseSolution (ray (φ - 4 * Real.pi * k / 5) t) := by
    rw [family, rotationFactor_mul_ray]
  rw [hu, ← algebraicPolynomial_rotation k N t φ ht0, ← mul_sub, norm_mul,
    norm_pow, rotationFactor_norm, one_pow, one_mul]
  exact hh

end WP.Analysis.PainleveGIKMActual
