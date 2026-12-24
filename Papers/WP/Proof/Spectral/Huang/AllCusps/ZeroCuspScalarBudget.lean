import Mathlib

noncomputable section
namespace WP.V5.Spectral.ZeroCuspTransfer
open Real

lemma coefficient_scale_enlarge (C D i Q : ℕ) (hC : 1 ≤ C) (hQ : 1 ≤ Q) :
    (((C*(Q+i):ℕ):ℝ)^(D*i)) ≤ (((2*C*(Q+i):ℕ):ℝ)^((2*D+8)*i)) := by
  have hb : (C*(Q+i):ℕ) ≤ 2*C*(Q+i) := by nlinarith [Nat.zero_le (C*(Q+i))]
  have hbase : (1:ℝ) ≤ ((2*C*(Q+i):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*C*(Q+i) by nlinarith)
  calc
    _ ≤ (((2*C*(Q+i):ℕ):ℝ)^(D*i)) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _
    _ ≤ _ := pow_le_pow_right₀ hbase (Nat.mul_le_mul_right i (by omega))

/-- The extrapolation loss remains within the SAME source order-factor family:
one enlarged base and one fixed enlarged exponent, independent of i,Q,n. -/
lemma zero_cusp_factor_budget (C D i Q : ℕ) (hC : 1 ≤ C) (hi : 2 ≤ i) (hQ : 1 ≤ Q) :
    ((i+1:ℝ)^(i+1)*(i+2:ℝ)^i)*(((C*(Q+i):ℕ):ℝ)^(D*i)) ≤
      (((2*C*(Q+i):ℕ):ℝ)^((2*D+8)*i)) := by
  let B : ℝ := ((2*C*(Q+i):ℕ):ℝ)
  have hCi : Q+i ≤ C*(Q+i) := Nat.le_mul_of_pos_left _ (by omega)
  have hib : (i+2:ℝ) ≤ B := by
    have hh : i+2 ≤ 2*C*(Q+i) := by nlinarith
    dsimp [B]
    exact_mod_cast hh
  have hbase : 1 ≤ B := by
    have hh : (1:ℝ) ≤ i+2 := by have h:=Nat.cast_nonneg (α:=ℝ) i;linarith
    exact hh.trans hib
  have hCB : (((C*(Q+i):ℕ):ℝ)) ≤ B := by
    dsimp [B]
    exact_mod_cast (show C*(Q+i) ≤ 2*C*(Q+i) by nlinarith [Nat.zero_le (C*(Q+i))])
  have hp : (i+1:ℝ)^(i+1)*(i+2:ℝ)^i ≤ B^(3*i) := by
    calc
      _ ≤ (i+2:ℝ)^(i+1)*(i+2:ℝ)^i := by gcongr;linarith
      _ = (i+2:ℝ)^(2*i+1) := by rw [←pow_add];congr 1;omega
      _ ≤ (i+2:ℝ)^(3*i) := pow_le_pow_right₀ (by have h:=Nat.cast_nonneg (α:=ℝ) i;linarith) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hib _
  calc
    _ ≤ B^(3*i)*B^(D*i) := mul_le_mul hp (pow_le_pow_left₀ (by positivity) hCB _)
      (by positivity) (by positivity)
    _ = B^((D+3)*i) := by rw [←pow_add];congr 1;ring
    _ ≤ _ := pow_le_pow_right₀ hbase (Nat.mul_le_mul_right i (by omega))

end WP.V5.Spectral.ZeroCuspTransfer
