import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RawFollowup

/-- The literal second scalar budget in source Lemma J.4(vi), before any
replacement of the printed base2 by an unspecified order constant. -/
theorem literal_near_factorial_budget_nat (t D b : ℕ)
    (ht : 2 ≤ t) (hD : D + 1 ≤ t) (hb : b ≤ t + 1) :
    2 * b * (D + 3)^(2*b) * D.factorial ≤ (2*t)^(5*t) := by
  have hbase : 1 ≤ 2*t := by omega
  have hcoeff : 2*b ≤ (2*t)^2 := by nlinarith
  have hshift : D+3 ≤ 2*t := by omega
  have hfac : D.factorial ≤ (2*t)^D := by
    calc
      _ ≤ D^D := Nat.factorial_le_pow D
      _ ≤ _ := by gcongr; omega
  calc
    _ ≤ (2*t)^2 * (2*t)^(2*b) * (2*t)^D := by gcongr
    _ = (2*t)^(2+2*b+D) := by rw [pow_add, pow_add]
    _ ≤ _ := by gcongr; omega

/-- Exact source substitution t=R+m+1 and D=max(m,R+1). The source
pattern bound b<=m+2 supplies all needed exponent bounds, includingm=1,R=0. -/
theorem literal_near_factorial_budget (m R b : ℕ) (hm : 1 ≤ m) (hb : b ≤ m+2) :
    (2*b : ℝ) * ((max m (R+1) + 3 : ℕ) : ℝ)^(2*b) *
        ((max m (R+1)).factorial : ℝ) ≤
      ((2*(R+m+1) : ℕ) : ℝ)^(5*(R+m+1)) := by
  have ht : 2 ≤ R+m+1 := by omega
  have hD : max m (R+1)+1 ≤ R+m+1 := by omega
  have hbt : b ≤ (R+m+1)+1 := by omega
  exact_mod_cast literal_near_factorial_budget_nat (R+m+1) (max m (R+1)) b ht hD hbt

end WP.V5.Spectral.RawFollowup
