import Papers.WP.Proof.Coefficients.V5StableEnvelope.PositiveMarking

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.CentralBridge
open WP.TightSeparating

lemma gammaWeight_le_succ (d : ℕ) (hd : 1 ≤ d) :
    gammaWeight d ≤ Real.Gamma ((d : ℝ) + 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hg : 0 ≤ Real.Gamma (d : ℝ) := (Real.Gamma_pos_of_pos hd0).le
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa using Real.sqrt_le_sqrt hd1
  calc
    _ ≤ Real.Gamma (d : ℝ) := div_le_self hg hs
    _ ≤ (d : ℝ) * Real.Gamma (d : ℝ) := by nlinarith
    _ = _ := (Real.Gamma_add_one hd0.ne').symm

/-- Every permitted marking order is absorbed exponentially in complexity;
all constants here are ordinary positive numbers, independent of the indices. -/
theorem fixed_scale_bound (D Z R : ℝ) (hD : 0 < D) (hZ : 0 < Z) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ d p : ℕ, 1 ≤ d → p ≤ 3*d →
      ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (theta * (d : ℝ)) * D * (Z⁻¹)^d *
        Real.rpow R ((p : ℝ)/2) * gammaWeight d ≤
          C^d * Real.Gamma ((d : ℝ)+1) := by
  let C := Real.exp 1 * max D 1 * max Z⁻¹ 1 * (max R 1)^3
  have hD1 : 1 ≤ max D 1 := le_max_right _ _
  have hZ1 : 1 ≤ max Z⁻¹ 1 := le_max_right _ _
  have hR1 : 1 ≤ max R 1 := le_max_right _ _
  have hC : 0 < C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro d p hd hp theta htheta
  have he : Real.exp (theta * (d : ℝ)) ≤ (Real.exp 1)^d := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity,htheta.2]
  have hDb : D ≤ (max D 1)^d := (le_max_left _ _).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hD1 hd)
  have hZb : (Z⁻¹)^d ≤ (max Z⁻¹ 1)^d :=
    pow_le_pow_left₀ (inv_nonneg.mpr hZ.le) (le_max_left _ _) d
  have hp' : (p : ℝ)/2 ≤ (3*d : ℕ) := by
    have hpR : (p : ℝ) ≤ (3*d : ℕ) := by exact_mod_cast hp
    have hp0 : (0 : ℝ) ≤ p := by positivity
    linarith
  have hRb : Real.rpow R ((p : ℝ)/2) ≤ ((max R 1)^3)^d := by
    calc
      _ ≤ Real.rpow (max R 1) ((p : ℝ)/2) := by
        exact Real.rpow_le_rpow hR.le (le_max_left _ _) (by positivity)
      _ ≤ Real.rpow (max R 1) ((3*d : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR1 hp'
      _ = _ := by simp only [Real.rpow_eq_pow,Real.rpow_natCast,pow_mul]
  have hg := gammaWeight_le_succ d hd
  have hg0 : 0 ≤ gammaWeight d := (gammaWeight_pos d hd).le
  have hgp : 0 ≤ Real.Gamma ((d : ℝ)+1) := (Real.Gamma_pos_of_pos (by positivity)).le
  calc
    _ ≤ (Real.exp 1)^d * (max D 1)^d * (max Z⁻¹ 1)^d *
        ((max R 1)^3)^d * Real.Gamma ((d : ℝ)+1) := by
      gcongr
      exact (Real.rpow_pos_of_pos hR _).le
    _ = _ := by simp only [C,mul_pow]

end WP.V5.DenseGeometry.CentralBridge
