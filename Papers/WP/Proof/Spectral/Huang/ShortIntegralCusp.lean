import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierSplit
import Papers.WP.Proof.Spectral.Huang.SimpleIntegralCusp
import Papers.WP.Proof.Spectral.Huang.Identification.DirectLimit.FinitePrefix
import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBoundsActual
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualLimitCoefficients

/-! Identification of the inverse-genus coefficients below the first Euler cutoff. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.DirectLimitIdentification
open WP WP.External RetainedProof CriticalCountProof CoefficientIdentification Filter Finset Real

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T B : ℝ}

include A

/-- The literal inverse limits along the given family's ambient genera agree
with the finite simple coefficients below the first carrier threshold. -/
theorem short_limit_eq_simple (n R j : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R)
    (hf : HuangTest f T B) (hT : T < Real.pi / 2) :
    actualLimitCoefficients G H j n f = actualSimpleCoefficient G n R j f := by
  let fs : HuangTestSpace := ofHuangTest f T B hf
  have hcutoff : actualFunctionCutoff f = testCutoff fs := actualFunctionCutoff_on_space fs
  have hs : ∀ x : ℝ, actualFunctionCutoff f < |x| → f x = 0 := by
    rw [hcutoff]
    exact (test_valid fs).2.2.2.2.2
  let κ : HuangCoefficients := fun r m u => actualSimpleCoefficient G m R r u
  let b : ℕ → ℝ := fun r => orbitalSeriesCoefficient κ n r fs
  obtain ⟨C, _, hmain⟩ := actual_simple_orbital_uniform P G
  obtain ⟨K, hK, htail⟩ := actual_fixed_tail_bounds P G n R T hf.1
  let ρ := huangOrder R T
  let V : ℝ := ((C * ρ : ℕ) : ℝ) ^ (C * ρ)
  let D : ℝ := (K + (n + 1 : ℝ) ^ (R + 2) * V) * V * exp (3 * T) * B
  have hB := hf.2.1
  have hD : 0 ≤ D := by dsimp [D, V]; positivity
  have hdom : ∀ᶠ g : ℕ in atTop, ((C * ρ : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ (g : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have he : ∀ᶠ g : ℕ in atTop, 0 < (g : ℝ) ∧
      |huangOrbitalExpectation G H g n f (actualFunctionCutoff f) -
        ∑ r ∈ range (R + 1), b r / (g : ℝ) ^ r| ≤ (D + 1) / (g : ℝ) ^ (R + 1) := by
    filter_upwards [htail, hdom, eventually_ge_atTop (R + 3)] with g ht hd hg
    have hg3 : 3 ≤ g := by omega
    have hN : 2 * R < ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
    have hE : 0 ≤ K / (g : ℝ) ^ (R + 1) := by positivity
    have hh := hmain g n R f T B (K / (g : ℝ) ^ (R + 1)) hg3 hf hE hd hN ht.2
    refine ⟨by exact_mod_cast (show 0 < g by omega), ?_⟩
    rw [orbital_expectation_cutoff_independent G H g n f _ T hs hf.2.2.2.2.2,
      short_expectation_eq_simple G H A hg3 hf hT]
    dsimp only [b]
    rw [orbital_series_sum, ← sub_sub]
    refine hh.trans (le_trans ?_ (div_le_div_of_nonneg_right
      (show D ≤ D + 1 by linarith) (by positivity : 0 ≤ (g : ℝ) ^ (R + 1))))
    dsimp [D, V, ρ]
    exact le_of_eq (by ring)
  obtain ⟨g₀, hg₀⟩ := eventually_atTop.mp he
  have h := inverseLimitCoefficient_eq_of_finite_remainder
    (fun i => huangOrbitalExpectation G H (i + 3) n f (actualFunctionCutoff f))
    (fun i => ((i + 3 : ℕ) : ℝ)) b R shifted_genus_tendsto
    ⟨D + 1, by positivity, g₀, fun i hi => hg₀ (i + 3) (by omega)⟩ j hjR
  simpa only [b, orbitalSeriesCoefficient, ite_eq_right (show j ≠ 0 by omega), κ, fs,
    ofHuangTest, actualLimitCoefficients] using h

/-- Every positive inverse-genus coefficient is a polynomial of degree at most
the order plus one in the cusp count, including zero cusps, in this window. -/
theorem short_cusp_polynomiality (j : ℕ) (hj : 1 ≤ j)
    (hf : HuangTest f T B) (hT : T < Real.pi / 2) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, p.eval (n : ℝ) = actualLimitCoefficients G H j n f := by
  obtain ⟨p, hp, he⟩ := simple_integral_cusp_polynomial G j hj hf
  exact ⟨p, hp, fun n => (he n).trans (short_limit_eq_simple G H A n j j hj le_rfl hf hT).symm⟩

end WP.V5.Spectral.DirectLimitIdentification
