import Papers.WP.Proof.Analysis.FiniteExpGevrey
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Large-degree exponential errors fit the single-order weight at every L. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5

lemma quadratic_degree_exponential_bound (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ((D : ℝ) + 1) ^ 2 ≤ C * Real.exp (σ * D) := by
  refine ⟨2 / σ ^ 2 + 2 / σ + 1, by positivity, ?_⟩
  intro D
  have hx : 0 ≤ σ * D := by positivity
  have h2 := Real.pow_div_factorial_le_exp (σ * D) hx 2
  have h1 := Real.pow_div_factorial_le_exp (σ * D) hx 1
  have h0 := Real.one_le_exp hx
  norm_num at h1 h2
  have hs2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hd1 : (D : ℝ) ≤ Real.exp (σ * D) / σ := (le_div_iff₀ hσ).mpr (by nlinarith only [h1])
  have hd2 : (D : ℝ) ^ 2 ≤ 2 * Real.exp (σ * D) / σ ^ 2 :=
    (le_div_iff₀ hs2).mpr (by nlinarith only [h2])
  calc
    _ ≤ 2 * Real.exp (σ * D) / σ ^ 2 + 2 * (Real.exp (σ * D) / σ) + Real.exp (σ * D) := by nlinarith only [hd1, hd2, h0]
    _ = _ := by ring

lemma exponential_error_single_weight (b A M a h : ℝ) (p L : ℕ)
    (hb : 0 < b) (hA : 0 < A) (hM : 0 < M) (ha : 0 < a) (haA : a ≤ A) (hh : 0 < h) :
    Real.exp (-b * h) ≤ (A / (b * M)) ^ L * ((p : ℝ) + M * L / a) ^ L / h ^ L := by
  have hTaylor := Real.pow_div_factorial_le_exp (b * h) (mul_pos hb hh).le L
  have hFact : (L.factorial : ℝ) ≤ (L : ℝ) ^ L := by
    exact_mod_cast Nat.factorial_le_pow L
  have hmult : (b * h) ^ L ≤ (L.factorial : ℝ) * Real.exp (b * h) :=
    by simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0 : ℝ) < L.factorial)).mp hTaylor
  have hnorm : Real.exp (-b * h) ≤ (L.factorial : ℝ) / (b * h) ^ L := by
    rw [show -b * h = -(b * h) by ring, Real.exp_neg]
    apply (le_div_iff₀ (pow_pos (mul_pos hb hh) L)).mpr
    simpa only [div_eq_mul_inv, mul_comm] using (div_le_iff₀ (Real.exp_pos _)).mpr hmult
  have hscale : (L : ℝ) ≤ A / M * ((p : ℝ) + M * L / a) := by
    have hden := div_le_div_of_nonneg_left (mul_nonneg hM.le (Nat.cast_nonneg L)) ha (haA)
    have hid : A / M * (M * L / A) = (L : ℝ) := by field_simp
    calc
      _ = A / M * (M * L / A) := hid.symm
      _ ≤ A / M * (M * L / a) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg p)) (by positivity)
  calc
    _ ≤ (L : ℝ) ^ L / (b * h) ^ L := hnorm.trans (div_le_div_of_nonneg_right hFact (by positivity))
    _ ≤ (A / M * ((p : ℝ) + M * L / a)) ^ L / (b * h) ^ L :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg L) hscale L) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, div_pow, div_pow]; ring

#print axioms quadratic_degree_exponential_bound
#print axioms exponential_error_single_weight
end WP.HigherOrder.V5
