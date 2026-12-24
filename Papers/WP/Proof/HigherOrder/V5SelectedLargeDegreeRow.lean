import Papers.WP.Proof.HigherOrder.V5ActualProfilePathIdentity
import Papers.WP.Proof.HigherOrder.V5ActualLargeDegree

/-! Large and invalid degree forcing at the exact same selected kernel radius. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma selected_actual_large_degree_exponential (P : PsiTheory)
    (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁)
    (hσ₁ : σ₁ < Real.log mergerKernelRadius) (hA : 0 < A) :
      ∃ C B M₀ δ₀ : ℝ, 0 < C ∧ 0 < B ∧ 2 ≤ M₀ ∧ 0 < δ₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A →
      ∀ g L : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
      1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) ≤ δ₀ →
      (complexity g d.length : ℝ) / 4 ≤ d.sum →
      |profile P g d Y - ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
        C * B ^ L * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) := by
  obtain ⟨C₀, B₀, Mc, hC₀, hB₀, hMc, hprofile, _hscalar⟩ := selected_actual_gevrey_coefficients P σ₀ hσ₀ (hσ.trans hσ₁)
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
    have hb' := hprofile j d hd Y hY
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


#print axioms selected_actual_large_degree_exponential
end WP.HigherOrder.V5
