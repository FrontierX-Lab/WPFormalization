import Papers.WP.Proof.Analysis.WeightNonnegative

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct Filter
open scoped Topology

theorem inverse_factor_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < WP.realCoeff (inverseFactor a) n := by
  have h : inverseFactor a = fun z : ℂ => (1 - ((a⁻¹ : ℝ) : ℂ) * z)⁻¹ := by
    funext z
    rw [inverseFactor, factor_as_scaled]
  rw [h, realCoeff_comp_mul_left (fun z : ℂ => (1 - z)⁻¹) a⁻¹ n]
  apply mul_pos (pow_pos (inv_pos.mpr ha) n)
  simpa only [pow_one] using inverseLinear_coeff_pos 1 n zero_lt_one

theorem factor_le_product {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {s : Finset ℕ}
    (hs : 0 ∈ s) (n : ℕ) :
    WP.realCoeff (inverseFactor (a 0)) n ≤ WP.realCoeff (finiteInverse a s) n := by
  let F := finiteInverse a (s.erase 0)
  have hh : finiteInverse a s = fun z => inverseFactor (a 0) z * F z := by
    funext z
    exact (Finset.mul_prod_erase _ (fun i => inverseFactor (a i) z) hs).symm
  have hF : AnalyticAt ℂ F 0 ∧ NonnegativeCoefficients F :=
    finiteInverse_nonnegative a ha _
  have hzero : WP.realCoeff F 0 = 1 := by
    simp [WP.realCoeff, WP.coeff, F, finiteInverse, inverseFactor, factor_zero]
  have hG := inverseFactor_nonnegative (a 0) (ha 0)
  rw [hh, ← realTaylor_coeff (fun z => _ * F z) n,
    realTaylor_mul (inverseFactor_analytic _) hF.1 hG.1 hF.2.1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [realTaylor_coeff]
  convert Finset.single_le_sum
    (s := Finset.range (n + 1)) (f := fun i =>
      WP.realCoeff (inverseFactor (a 0)) i * WP.realCoeff F (n - i))
    (fun i _ => mul_nonneg (hG.2 i) (hF.2.2 (n - i)))
    (Finset.mem_range.mpr (Nat.lt_succ_self n)) using 1
  simp [hzero]

theorem inverse_product_pos (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf₀ : f 0 = 1)
    (a : ℕ → ℝ) (ha₀ : 0 < a 0) (ha : ∀ i, a 0 ≤ a i)
    (hSum : Summable (fun i : ℕ => (a i)⁻¹))
    (hProd : ∀ z : ℂ, ‖z‖ < 1 → HasProd (fun i : ℕ => 1 - z / (a i : ℂ)) (f z))
    (n : ℕ) : 0 < WP.realCoeff (fun z => (f z)⁻¹) n := by
  have hai (i) : 0 < a i := ha₀.trans_le (ha i)
  have hSum' : Summable (fun i : ℕ => 1 / a i) := by simpa only [one_div] using hSum
  obtain ⟨δ, hδ, _, hδa, hNZ, hU⟩ :=
    locally_uniform_inverse_product f a (a 0) 1 ha₀ zero_lt_one ha hSum' hProd
  have ht := coefficients_tendsto_inverse f hf (by rw [hf₀]; exact one_ne_zero)
    a hai δ hδ hδa hNZ hU n
  have hRe : Tendsto (fun s : Finset ℕ => WP.realCoeff (finiteInverse a s) n) atTop
      (𝓝 (WP.realCoeff (fun z => (f z)⁻¹) n)) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht
  apply (inverse_factor_pos ha₀ n).trans_le
  apply ge_of_tendsto hRe
  filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with s hs
  exact factor_le_product hai (hs (by simp)) n

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
