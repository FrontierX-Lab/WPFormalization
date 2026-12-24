import Papers.WP.Proof.HigherOrder.V5ActualDilatonKernel

/-! Every actual scalar component and every nonempty actual profile have
geometric forcing on large weights at the same selected kernel radius. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma selected_actual_large_weight_exponential
    (P : PsiTheory) (σ₀ σ₁ A δ₀ : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (_hA : 0 < A) (hgap : σ₀ < Real.log mergerKernelRadius) (hδ₀ : 0 < δ₀) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 0 < B ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 1 ≤ L →
      (∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
        δ₀ ≤ exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profile P g d Y - truncationValue (formalProfile P Y d) L (1 / (complexity g d.length : ℝ))| ≤
          D * B ^ L * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L * Real.exp ((σ₁ + a) * d.sum)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → 1 ≤ complexity g p →
        δ₀ ≤ exponentialOrderScale M a p L / (complexity g p : ℝ) → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCorrection P g p Y - truncationValue (formalCusp P Y p) L (1 / (complexity g p : ℝ))| +
        |genusCorrection P g p Y - truncationValue (formalGenus P Y p) L (1 / (complexity g p : ℝ))| ≤
          D * B ^ L * exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L) := by
  obtain ⟨C, B, Mc, hC, hB, hMc, hprof, hscalar⟩ := selected_actual_coefficients_ge_one P σ₀ hσ₀ hgap
  obtain ⟨X, hX, hbound⟩ := scalar_corrections_abs_uniform P
  let M₀ := max 2 (Mc * A)
  let D := 1 + C + 2 * (X + C)
  let B' := 2 * max B δ₀⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  have hB' : 0 < B' := by dsimp [B']; have ht := le_max_left B δ₀⁻¹; positivity
  refine ⟨D, B', M₀, hD, hB', le_max_left _ _, ?_⟩
  intro M hM a ha haA L hL
  have hM0 : 0 ≤ M := by linarith [((le_max_left _ _).trans hM : (2 : ℝ) ≤ M)]
  have hMcM : Mc * A ≤ M := (le_max_right _ _).trans hM
  have hMcMa : Mc ≤ M / a := (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left haA hMc.le).trans hMcM)
  have hcoefscale (p j : ℕ) : (p : ℝ) + Mc * j ≤ (p : ℝ) + (M / a) * j :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hMcMa (Nat.cast_nonneg _))
  constructor
  · intro g d hd hs hh hδ Y hY
    let h : ℝ := complexity g d.length
    let Z := exponentialOrderScale M a d.length L
    let ED := Real.exp ((σ₁ + a) * d.sum)
    have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g d.length by omega)
    have hZ : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
    obtain ⟨hn, hu⟩ := (profile_monotone P g d hs 0 (by omega) Y hY).2
    have hx : |profile P g d Y| ≤ 1 := by simpa only [abs_of_nonneg hn] using hu
    have hED : 1 ≤ ED := Real.one_le_exp (by have hσ := hσ₀.trans_le hσσ; positivity)
    have hf (j : ℕ) (hj : j < L) : |PowerSeries.coeff j (formalProfile P Y d) * (1 / h) ^ j| ≤ C * B ^ j * (Z / h) ^ j * ED := by
      have hw : (d.length : ℝ) + Mc * j ≤ Z := by
        have h1 := hcoefscale d.length j
        have h2 := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ L by exact_mod_cast hj.le) (show 0 ≤ M / a by positivity)
        simpa only [Z, exponentialOrderScale, div_mul_eq_mul_div] using h1.trans (add_le_add le_rfl h2)
      have he : Real.exp (σ₀ * d.sum) ≤ ED := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : σ₀ ≤ σ₁ + a) (Nat.cast_nonneg _))
      have hb := (hprof j d hd Y hY).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw j) (by positivity)) he (Real.exp_pos _).le (by positivity))
      rw [abs_mul, abs_pow, abs_of_pos (one_div_pos.mpr hh0)]
      exact (mul_le_mul_of_nonneg_right (by simpa only [formalProfile, PowerSeries.coeff_mk] using hb) (by positivity)).trans_eq (by rw [div_pow]; ring)
    have hb := finite_expansion_large_weight_exponential (profile P g d Y)
      (fun j => PowerSeries.coeff j (formalProfile P Y d) * (1 / h) ^ j) L 1 C B δ₀ (Z / h) ED
      (by norm_num) (by linarith) (by linarith) hδ₀ hδ hED hx hf
    apply hb.trans
    have ht := mul_le_mul_of_nonneg_right (show 1 + C ≤ D by dsimp [D]; linarith) (show 0 ≤ B' ^ L * Z ^ L / h ^ L * ED by positivity)
    convert ht using 1 <;> simp only [B', Z, h, ED, div_pow] <;> ring
  · intro g p hp hs hh hδ Y hY
    have hc (j q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
        |cuspCoefficient P Y q j| + |genusCoefficient P Y q j| ≤ C * B ^ j * (q + (M / a) * j) ^ j :=
      (hscalar j q hq Y hY).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hcoefscale q j) j) (by positivity))
    have hb := scalar_large_weight_exponential_from_coefficients P C B (M / a) δ₀ X
      (by linarith) (by linarith) (by positivity) hδ₀ hX.le hbound hc g p L hp hs hh Y hY
      (by simpa only [exponentialOrderScale, div_mul_eq_mul_div] using hδ)
    simp only [truncationValue_at_inverse, formalCusp, formalGenus, PowerSeries.coeff_mk]
    apply hb.trans
    have hZsc := exponentialOrderScale_nonneg hM0 ha p L
    have ht := mul_le_mul_of_nonneg_right (show 2 * (X + C) ≤ D by dsimp [D]; linarith) (show 0 ≤ B' ^ L * exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L by positivity)
    convert ht using 1 <;> simp only [B', exponentialOrderScale, div_mul_eq_mul_div] <;> ring

#print axioms selected_actual_large_weight_exponential
end WP.HigherOrder.V5
