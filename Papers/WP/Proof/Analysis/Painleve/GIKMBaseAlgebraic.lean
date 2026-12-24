import Papers.WP.Proof.Analysis.Painleve.GIKMNativePolynomial
import Papers.WP.Proof.Analysis.Painleve.FullNativeWatson
import Papers.WP.Proof.Analysis.Painleve.GIKMWideAnalytic

/-! The original fixed-order algebraic expansion on the complete original
closed k=0 sector, with N=0 treated as a separate error estimate. -/
noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Filter PainleveBorel WP.HigherOrder WP.External.PainleveAnalytic

lemma algebraic_watson_scaling (N : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.rpow (PainleveRotatedNative.action * Real.rpow t (5 / 4))
        (-((2 * N + 1 + 1 : ℕ) : ℝ)) * Real.rpow t (1 / 2) =
      Real.rpow PainleveRotatedNative.action (-((2 * N + 1 + 1 : ℕ) : ℝ)) *
        Real.rpow t (-(5 * (N : ℝ) + 4) / 2) := by
  simp only [Real.rpow_eq_pow]
  rw [Real.mul_rpow PainleveRotatedNative.action_pos.le (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, mul_assoc, ← Real.rpow_add ht]
  congr 1
  push_cast
  ring

theorem baseSolution_fixed_algebraic_pos (N : ℕ) (hN : 1 ≤ N) (ε : ℝ)
    (hε : 0 < ε) (hεpi : ε < 4 * Real.pi / 5) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t →
      -6 * Real.pi / 5 + ε ≤ φ → φ ≤ 2 * Real.pi / 5 - ε →
      ‖baseSolution (ray φ t) - algebraicPolynomial zeroInstantonCoefficient N t φ‖ ≤
        C * Real.rpow t (-(5 * (N : ℝ) + 4) / 2) := by
  obtain ⟨C,T,hC,_hT,hw⟩ := baseSolution_fixed_native_watson (2 * N + 1)
    (5 * ε / 4) (by positivity) (by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (inversePolar_radius_tendsto.eventually (eventually_ge_atTop T))
  let D := C * Real.rpow PainleveRotatedNative.action (-((2 * N + 1 + 1 : ℕ) : ℝ))
  have hD : 0 < D := mul_pos hC
    (Real.rpow_pos_of_pos PainleveRotatedNative.action_pos _)
  refine ⟨D,max R 1,hD,lt_max_of_lt_right zero_lt_one,?_⟩
  intro t φ ht hlo hhi
  have ht0 : 0 < t := (lt_max_of_lt_right zero_lt_one).trans_le ht
  have hφlo : -6 * Real.pi / 5 < φ := by linarith
  have hφhi : φ < 2 * Real.pi / 5 := by linarith
  have hh := hw (PainleveRotatedNative.action * Real.rpow t (5 / 4)) (5 * φ / 4)
    (hR t ((le_max_left _ _).trans ht)) (by linarith) (by linarith)
  rw [← inversePolar_eq_ray t φ ht0, coordinate_inversePolar t φ ht0 hφlo hφhi,
    fifthRoot_inversePolar_norm_square t φ ht0 hφlo hφhi] at hh
  change ‖baseSolution (ray φ t) - nativePIApproximation N (inversePolar t φ)‖ ≤ _ at hh
  rw [nativePIApproximation_eq_original N hN t φ ht0 hφlo hφhi] at hh
  refine hh.trans_eq ?_
  rw [mul_assoc, algebraic_watson_scaling N t ht0]
  dsimp [D]
  ring

/-- The original N=0 truncation omits the nonzero g=1 term. It is bounded
separately at its true t^-2 order, including both angular endpoints. -/
theorem baseSolution_fixed_algebraic_zero (ε : ℝ) (hε : 0 < ε)
    (hεpi : ε < 4 * Real.pi / 5) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t →
      -6 * Real.pi / 5 + ε ≤ φ → φ ≤ 2 * Real.pi / 5 - ε →
      ‖baseSolution (ray φ t) - algebraicPolynomial zeroInstantonCoefficient 0 t φ‖ ≤
        C * Real.rpow t (-(5 * (0 : ℝ) + 4) / 2) := by
  obtain ⟨C,R,hC,hR,hb⟩ := baseSolution_fixed_algebraic_pos 1 (by omega) ε hε hεpi
  refine ⟨C + 1,max R 1,by positivity,lt_max_of_lt_left hR,?_⟩
  intro t φ ht hlo hhi
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hh := hb t φ ((le_max_left _ _).trans ht) hlo hhi
  have hp : Real.rpow t (-(9 / 2 : ℝ)) ≤ Real.rpow t (-2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have ha := algebraicPolynomial_one_sub_zero_bound t φ ht0
  norm_num only [mul_zero, zero_add, neg_div, neg_mul] at hh ⊢
  calc
    _ ≤ ‖baseSolution (ray φ t) - algebraicPolynomial zeroInstantonCoefficient 1 t φ‖ +
        ‖algebraicPolynomial zeroInstantonCoefficient 1 t φ -
          algebraicPolynomial zeroInstantonCoefficient 0 t φ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * Real.rpow t (-(9 / 2 : ℝ)) + Real.rpow t (-2) :=
      add_le_add hh ha
    _ ≤ (C + 1) * Real.rpow t (-2) := by nlinarith [mul_le_mul_of_nonneg_left hp hC.le]

theorem baseSolution_fixed_algebraic (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hεpi : ε < 4 * Real.pi / 5) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t →
      -6 * Real.pi / 5 + ε ≤ φ → φ ≤ 2 * Real.pi / 5 - ε →
      ‖baseSolution (ray φ t) - algebraicPolynomial zeroInstantonCoefficient N t φ‖ ≤
        C * Real.rpow t (-(5 * (N : ℝ) + 4) / 2) := by
  cases N with
  | zero => simpa only [Nat.cast_zero] using baseSolution_fixed_algebraic_zero ε hε hεpi
  | succ N => exact baseSolution_fixed_algebraic_pos (N + 1) (by omega) ε hε hεpi

end WP.Analysis.PainleveGIKMActual
