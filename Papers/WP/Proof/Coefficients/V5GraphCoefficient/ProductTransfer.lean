import Papers.WP.Proof.Coefficients.V5GraphCoefficient.PointMass
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Normalization

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set RandomGeometry
open scoped BigOperators

/-- The actual product-to-parent transfer, at the original exact saddle.
The signed integer power retains inherited-cusp count zero. -/
theorem actual_product_coefficient_transfer (P : PsiTheory) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      ∀ (b g d a₀ n : ℕ) (p a : Fin b → ℕ),
      (∀ i, 1 ≤ p i) → (∑ i, a i) = g - d → 2*d + b + 16 ≤ g →
      a₀ ≤ n → M ≤ min (complexity g 1 : ℝ) ((n - 1 : ℕ) : ℝ) →
      ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (2*(g : ℝ) - 1)*Psi x = (n : ℝ) - 1 →
        realCoeff (exteriorProduct P p a) (n - a₀) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          K * x^((a₀ : ℤ) - 1) *
            ((exteriorProduct P p a (x : ℂ)).re / markedF P g 1 x) := by
  obtain ⟨C,hC,hnum⟩ := actual_product_point_mass P
  obtain ⟨M,hM,hden⟩ := marked_saddle_mass_bounds P 1 (by norm_num)
  let c : ℝ := 1/(2*Real.sqrt (2*Real.pi))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C/c,M,div_pos hC hc,hM,?_⟩
  intro b g d a₀ n p a hp ha hg ha₀ hsize x hx hsaddle
  have hg1 : 1 ≤ g := by omega
  have hnreal : 0 < ((n - 1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hn : 1 ≤ n := by
    have hnp : 0 < n - 1 := by exact_mod_cast hnreal
    omega
  have hcenter : ((n - 1 : ℕ) : ℝ) = (complexity g 1 : ℝ)*Psi x := by
    rw [Nat.cast_sub hn,primitive_complexity g hg1]
    simpa only [Nat.cast_one] using hsaddle.symm
  have hh : 0 < (complexity g 1 : ℝ) := hM.trans_le (hsize.trans (min_le_left _ _))
  let σ : ℝ := Real.sqrt ((complexity g 1 : ℝ)*euler Psi x)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh
    (mul_pos hx.1 (Analysis.Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)))
  have hF : 0 < markedF P g 1 x := marked_real_positive P g 1 (by norm_num) x hx
  have hX : 0 < (exteriorProduct P p a (x : ℂ)).re := product_real_positive P p a hp x hx
  have hD : 0 < cuspMass P g 1 (n - 1) x := by
    have hd := (hden g (n - 1) x hx hcenter hsize).1
    exact (mul_pos_iff_of_pos_left hσ).mp (hc.trans_le hd)
  have hB : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) := by
    have he : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) * x^(n - 1) :=
      (div_pos_iff_of_pos_right hF).mp hD
    exact (mul_pos_iff_of_pos_right (pow_pos hx.1 _)).mp he
  have hN0 : 0 ≤ realCoeff (exteriorProduct P p a) (n - a₀) * x^(n - a₀) /
      (exteriorProduct P p a (x : ℂ)).re :=
    div_nonneg (mul_nonneg ((product_positiveJets P p a hp).coefficient_nonneg _).1
      (pow_nonneg hx.1.le _)) hX.le
  have hPN := hnum b g d p a hp ha hg x hx (n - a₀)
  have hPN' : σ * (realCoeff (exteriorProduct P p a) (n - a₀) * x^(n - a₀) /
      (exteriorProduct P p a (x : ℂ)).re) ≤ C := by
    simpa only [mul_comm] using (le_div_iff₀ hσ).mp hPN
  have hPD := (hden g (n - 1) x hx hcenter hsize).1
  have hratio := mass_ratio_bound σ c C _ _ hc hN0 hD hPN' hPD
  rw [normalized_coefficient_ratio _ _ _ _ x (n - a₀) (n - 1) hB.ne' hX.ne' hF.ne' hx.1.ne',
    index_power_identity x hx.1.ne' n a₀ hn ha₀]
  apply mul_le_mul_of_nonneg_right ?_ (div_nonneg hX.le hF.le)
  apply mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hx.1.le _)
  exact hratio

end WP.V5.Stage1.GraphCoefficient
