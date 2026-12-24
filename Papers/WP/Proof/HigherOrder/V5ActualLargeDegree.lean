import Papers.WP.Proof.HigherOrder.V5ActualLargeWeight
import Papers.WP.Proof.HigherOrder.V5ExponentialRemainderNumerics
import Papers.WP.Proof.HigherOrder.V5SingleWeightShift

/-! The actual large-degree and invalid-degree region, with a fixed exponent
margin and geometric forcing at every order. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma geometric_prefix_le_two (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) (L : ℕ) :
    (∑ j ∈ Finset.range L, r ^ j) ≤ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

lemma finite_large_degree_exponential (x : ℝ) (f : ℕ → ℝ) (L D : ℕ)
    (C r σ₀ σ₁ a h : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2)
    (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ < σ₁) (ha : 0 ≤ a) (hDh : h / 4 ≤ D)
    (hx : |x| ≤ 1) (hf : ∀ j : ℕ, j < L → |f j| ≤ C * r ^ j * Real.exp (σ₀ * D)) :
    |x - ∑ j ∈ Finset.range L, f j| ≤
      (1 + 2 * C) * Real.exp (-((σ₁ - σ₀) / 4) * h) * Real.exp ((σ₁ + a) * D) := by
  have hsum : (∑ j ∈ Finset.range L, |f j|) ≤ 2 * C * Real.exp (σ₀ * D) := by
    calc
      _ ≤ ∑ j ∈ Finset.range L, C * r ^ j * Real.exp (σ₀ * D) := Finset.sum_le_sum (fun j hj => hf j (Finset.mem_range.mp hj))
      _ = (C * Real.exp (σ₀ * D)) * (∑ j ∈ Finset.range L, r ^ j) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
      _ ≤ (C * Real.exp (σ₀ * D)) * 2 := mul_le_mul_of_nonneg_left (geometric_prefix_le_two r hr hr2 L) (by positivity)
      _ = _ := by ring
  have he : 1 ≤ Real.exp (σ₀ * D) := Real.one_le_exp (by positivity)
  have hphase : σ₀ * D ≤ -((σ₁ - σ₀) / 4) * h + (σ₁ + a) * D := by
    have hmargin := mul_le_mul_of_nonneg_left hDh (le_of_lt (sub_pos.mpr hσ))
    nlinarith [mul_nonneg ha (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  calc
    _ ≤ |x| + |∑ j ∈ Finset.range L, f j| := abs_sub _ _
    _ ≤ 1 + ∑ j ∈ Finset.range L, |f j| := add_le_add hx (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (1 + 2 * C) * Real.exp (σ₀ * D) := by linarith
    _ ≤ (1 + 2 * C) * Real.exp (-((σ₁ - σ₀) / 4) * h + (σ₁ + a) * D) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

lemma canonical_large_degree_gevrey_one (P : PsiTheory) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ σ₀ σ₁ A : ℝ, 0 < σ₀ → σ₀ < σ₁ → σ₁ < Real.log ρ → 0 < A →
      ∃ C B M₀ δ₀ : ℝ, 0 < C ∧ 0 < B ∧ 2 ≤ M₀ ∧ 0 < δ₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A →
      ∀ g L : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
      1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) ≤ δ₀ →
      (complexity g d.length : ℝ) / 4 ≤ d.sum →
      |profile P g d Y - ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
        C * B ^ L * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) := by
  obtain ⟨ρ, hρ, hcoef⟩ := canonical_real_gevrey_one_coefficients P
  refine ⟨ρ, hρ, ?_⟩
  intro σ₀ σ₁ A hσ₀ hσ hσ₁ hA
  obtain ⟨C₀, B₀, Mc, hC₀, hB₀, hMc, hprofile, hscalar⟩ := hcoef σ₀ hσ₀ (hσ.trans hσ₁)
  let b := (σ₁ - σ₀) / 4
  have hb : 0 < b := by dsimp [b]; linarith
  let M₀ := max 2 (Mc * A)
  let B := A / b + 1
  let δ₀ := 1 / (2 * B₀)
  refine ⟨1 + 2 * C₀, B, M₀, δ₀, by positivity, by dsimp [B]; positivity, le_max_left _ _, by dsimp [δ₀]; positivity, ?_⟩
  intro M hM a ha haA g L d hd hs hh hL Y hY hδ hD
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMcA : Mc * A ≤ M := (le_max_right _ _).trans hM
  let Z := exponentialOrderScale M a d.length L
  let h : ℝ := complexity g d.length
  have hhR : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g d.length by omega)
  have hZ : 0 ≤ Z := exponentialOrderScale_nonneg hM0.le ha _ _
  have hcscale (j : ℕ) (hj : j ≤ L) : (d.length : ℝ) + Mc * j ≤ Z := by
    have hMa : Mc * a ≤ M := (mul_le_mul_of_nonneg_left haA hMc.le).trans hMcA
    have h1 : Mc * j ≤ M * j / a := (le_div_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_right hMa (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ L by exact_mod_cast hj) hM0.le) ha.le
    dsimp [Z, exponentialOrderScale]
    linarith
  have hcoef' (j : ℕ) (hj : j < L) : |profileCoefficient P Y d j / h ^ j| ≤
      C₀ * (B₀ * Z / h) ^ j * Real.exp (σ₀ * d.sum) := by
    have hb' := hprofile j d Y hY
    rw [abs_div, abs_of_pos (pow_pos hhR j)]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hcscale j hj.le) j) (by positivity : 0 ≤ C₀ * B₀ ^ j))
      (Real.exp_pos (σ₀ * d.sum)).le
    exact (div_le_div_of_nonneg_right (hb'.trans hm) (pow_nonneg hhR.le _)).trans_eq (by rw [div_pow, mul_pow]; ring)
  have hr : 0 ≤ B₀ * Z / h := by positivity
  have hr2 : B₀ * Z / h ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hδ hB₀.le
    have he : B₀ * δ₀ = 1 / 2 := by dsimp [δ₀]; field_simp
    rw [he] at hm
    simpa only [mul_div_assoc] using hm
  obtain ⟨hpn, hpu⟩ := (profile_monotone P g d hs 0 (by omega) Y hY).2
  have hx : |profile P g d Y| ≤ 1 := by simpa only [abs_of_nonneg hpn] using hpu
  have hlarge := finite_large_degree_exponential (profile P g d Y) (fun j => profileCoefficient P Y d j / h ^ j)
    L d.sum C₀ (B₀ * Z / h) σ₀ σ₁ a h hC₀.le hr hr2 hσ₀.le hσ ha.le hD hx hcoef'
  have hforcing := exponential_error_single_weight b A M a h d.length L hb hA hM0 ha haA hhR
  have hB : A / (b * M) ≤ B := by
    have hdiv : A / (b * M) ≤ A / b := div_le_div_of_nonneg_left hA.le hb (by nlinarith)
    dsimp [B]
    linarith
  have hforcing' : Real.exp (-b * h) ≤ B ^ L * Z ^ L / h ^ L :=
    hforcing.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hB L) (pow_nonneg hZ _)) (pow_nonneg hhR.le _))
  exact hlarge.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hforcing' (by positivity)) (Real.exp_pos _).le).trans_eq (by ring))

#print axioms geometric_prefix_le_two
#print axioms finite_large_degree_exponential
#print axioms canonical_large_degree_gevrey_one
end WP.HigherOrder.V5
