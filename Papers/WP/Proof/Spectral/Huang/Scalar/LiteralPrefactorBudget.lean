import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RawFollowup

/-- The exact first scalar inequality of J.4(vi), including its sqrt(b),
with one order constant fixed before all carrier and truncation orders. -/
theorem literal_prefactor_budget (C : ℕ) (B : ℝ) (hC : 4 ≤ C)
    (hB : 2 ≤ B) (hBC : B ≤ C) (m R b : ℕ) (hm : 1 ≤ m) (hb : b ≤ m+2) :
    B^(b+2) * Real.sqrt (b : ℝ) * ((m-1).factorial : ℝ) ≤
      ((C*(R+m+1) : ℕ) : ℝ)^(3*(R+m+1)) := by
  let t := R+m+1
  let A : ℝ := (C*t : ℕ)
  have hmt : m+1 ≤ t := by dsimp [t]; omega
  have ht : 2 ≤ t := by omega
  have hprod : 4*t ≤ C*t := Nat.mul_le_mul_right t hC
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ C*t by omega)
  have hBA : B ≤ A := hBC.trans (by
    dsimp [A]
    exact_mod_cast (show C ≤ C*t by nlinarith))
  have hpow : B^(b+2) ≤ A^(b+2) := pow_le_pow_left₀ (by linarith) hBA _
  have hsqrt : Real.sqrt (b : ℝ) ≤ (b : ℝ)+1 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) b])
  have hsA : Real.sqrt (b : ℝ) ≤ A := hsqrt.trans (by
    dsimp [A]
    exact_mod_cast (show b+1 ≤ C*t by omega))
  have hfac : ((m-1).factorial : ℝ) ≤ A^(m-1) := by
    calc
      _ ≤ (((m-1 : ℕ) : ℝ))^(m-1) := by exact_mod_cast Nat.factorial_le_pow (m-1)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
        dsimp [A]
        exact_mod_cast (show m-1 ≤ C*t by omega)) _
  have hmain : B^(b+2) * Real.sqrt (b : ℝ) * ((m-1).factorial : ℝ) ≤ A^(3*t) := by
    calc
      _ ≤ A^(b+2) * A * A^(m-1) := mul_le_mul
        (mul_le_mul hpow hsA (Real.sqrt_nonneg _) (by positivity)) hfac
        (by positivity) (by positivity)
      _ = A^((b+2)+1+(m-1)) := by rw [← pow_succ,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hA (by omega)
  exact hmain

/-- Existential source form: C depends only on the fixed B, and is selected
before m,R,b. No carrier/order-dependent constant is introduced. -/
theorem literal_prefactor_budget_exists (B : ℝ) (hB : 2 ≤ B) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ m R b : ℕ, 1 ≤ m → b ≤ m+2 →
      B^(b+2) * Real.sqrt (b : ℝ) * ((m-1).factorial : ℝ) ≤
        ((C*(R+m+1) : ℕ) : ℝ)^(3*(R+m+1)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge B
  have hC : 4 ≤ max 4 N := le_max_left _ _
  have hBC : B ≤ (max 4 N : ℕ) := hN.trans (by exact_mod_cast le_max_right 4 N)
  exact ⟨max 4 N,hC,fun m R b hm hb => literal_prefactor_budget (max 4 N) B hC hB hBC m R b hm hb⟩

end WP.V5.Spectral.RawFollowup
