import Papers.WP.Proof.HigherOrder.V5SingleWeightShift
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-! V5 C1: actual coefficientwise complex kernel sums in an exponential degree norm.
The common geometric moment is proved; convergence is not a new premise. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma exponential_geometric_moment {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ → ℂ,
      (∀ l : ℕ, ‖w l‖ ≤ K / ρ ^ l) → ∀ σ : ℝ, σ ≤ σ₁ →
      Summable (fun l : ℕ => ((l : ℝ) + 1) ^ b * ‖w l‖ * Real.exp (σ * l)) ∧
      (∑' l : ℕ, ((l : ℝ) + 1) ^ b * ‖w l‖ * Real.exp (σ * l)) ≤ C := by
  let q := Real.exp σ₁ / ρ
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hρ).mpr hgap
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs : Summable (fun l : ℕ => ((l : ℝ) + 1) ^ b * q ^ l) := by
    have hs0 := summable_pow_mul_geometric_of_norm_lt_one b hqn
    have hs1 : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ b * q ^ (l + 1)) :=
      hs0.comp_injective (show Function.Injective (fun l : ℕ => l + 1) from
        fun _ _ h => Nat.add_right_cancel h)
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hfun : (fun l : ℕ => ((l : ℝ) + 1) ^ b * q ^ l) =
        (fun l : ℕ => (((l + 1 : ℕ) : ℝ) ^ b * q ^ (l + 1)) / q) := by
      funext l
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    rw [hfun]
    exact hs1.div_const q
  let C := K * (∑' l : ℕ, ((l : ℝ) + 1) ^ b * q ^ l) + 1
  have hsum0 : 0 ≤ ∑' l : ℕ, ((l : ℝ) + 1) ^ b * q ^ l :=
    tsum_nonneg (fun _ => by positivity)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w hw σ hσ
  have hp (l : ℕ) : ((l : ℝ) + 1) ^ b * ‖w l‖ * Real.exp (σ * l) ≤
      K * (((l : ℝ) + 1) ^ b * q ^ l) := by
    have hE : Real.exp (σ * l) ≤ Real.exp (σ₁ * l) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg l))
    have hq : q ^ l = Real.exp (σ₁ * l) / ρ ^ l := by
      change (Real.exp σ₁ / ρ) ^ l = _
      rw [div_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    calc
      _ ≤ ((l : ℝ) + 1) ^ b * (K / ρ ^ l) * Real.exp (σ₁ * l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hw l) (by positivity)) hE
          (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hq]; ring
  have hs' : Summable (fun l : ℕ => ((l : ℝ) + 1) ^ b * ‖w l‖ * Real.exp (σ * l)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hp (hs.mul_left K)
  refine ⟨hs', ?_⟩
  calc
    _ ≤ ∑' l : ℕ, K * (((l : ℝ) + 1) ^ b * q ^ l) := hs'.tsum_le_tsum hp (hs.mul_left K)
    _ = K * (∑' l : ℕ, ((l : ℝ) + 1) ^ b * q ^ l) := tsum_mul_left
    _ ≤ C := by dsimp [C]; linarith

/-- True coefficientwise total sums preserve the exponential degree norm. -/
lemma exponential_coefficient_sum_bound {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ → ℂ,
      (∀ l : ℕ, ‖w l‖ ≤ K / ρ ^ l) → ∀ σ : ℝ, σ ≤ σ₁ →
      ∀ (m n : ℕ) (B : ℝ), 0 ≤ B → ∀ f : ℕ → PowerSeries ℂ,
      (∀ l : ℕ, ‖PowerSeries.coeff n (f l)‖ ≤
        B * ((l : ℝ) + 1) ^ b * Real.exp (σ * (m + l))) →
      Summable (fun l : ℕ => w l * PowerSeries.coeff n (f l)) ∧
      ‖PowerSeries.coeff n (ComplexCanonical.coefficientSum
        (fun l => PowerSeries.C (w l) * f l))‖ ≤ C * B * Real.exp (σ * m) := by
  obtain ⟨C₀, hC₀, hmoment⟩ := exponential_geometric_moment hρ hgap hK b
  refine ⟨C₀, hC₀, ?_⟩
  intro w hw σ hσ m n B hB f hf
  obtain ⟨hs, hsum⟩ := hmoment w hw σ hσ
  let v := fun l : ℕ => ((l : ℝ) + 1) ^ b * ‖w l‖ * Real.exp (σ * l)
  have hs' : Summable (fun l : ℕ => (B * Real.exp (σ * m)) * v l) :=
    hs.mul_left (B * Real.exp (σ * m))
  have hp (l : ℕ) : ‖w l * PowerSeries.coeff n (f l)‖ ≤
      (B * Real.exp (σ * m)) * v l := by
    rw [norm_mul]
    calc
      _ ≤ ‖w l‖ * (B * ((l : ℝ) + 1) ^ b * Real.exp (σ * (m + l))) :=
        mul_le_mul_of_nonneg_left (hf l) (norm_nonneg _)
      _ = _ := by
        rw [mul_add, Real.exp_add]
        dsimp [v]
        ring
  have hn : Summable (fun l : ℕ => ‖w l * PowerSeries.coeff n (f l)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hs'
  refine ⟨Summable.of_norm hn, ?_⟩
  simp only [ComplexCanonical.coefficientSum, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  calc
    _ ≤ ∑' l : ℕ, ‖w l * PowerSeries.coeff n (f l)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' l : ℕ, (B * Real.exp (σ * m)) * v l := hn.tsum_le_tsum hp hs'
    _ = (B * Real.exp (σ * m)) * (∑' l : ℕ, v l) := tsum_mul_left
    _ ≤ (B * Real.exp (σ * m)) * C₀ :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

#print axioms exponential_geometric_moment
#print axioms exponential_coefficient_sum_bound

end WP.HigherOrder.V5
