import Mathlib

/-! Exact scalar exponent budgets for the actual Huang carrier bounds.
No tail, volume, spectrum or desired-result estimate is assumed. -/
noncomputable section
namespace WP.V5.Spectral.RawFollowup

lemma factorial_cast_le_common_pow (k A : ℕ) (h : k ≤ A) :
    (k.factorial : ℝ) ≤ (A : ℝ)^k := by
  have hf : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  exact hf.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) k)

/-- The source carrier prefactor spends at most three orders of the common base. -/
theorem carrier_volume_prefactor_budget
    (B : ℝ) (C m R b : ℕ)
    (hB : 2 ≤ B) (hC : 4 ≤ C) (hBC : B ≤ (C:ℝ))
    (hm : 1 ≤ m) (hb : b ≤ m+2) :
    let t := R+m+1
    B^(b+2) * ((m-1).factorial:ℝ) ≤ ((C*t:ℕ):ℝ)^(3*t) := by
  let t := R+m+1
  let A : ℝ := ((C*t:ℕ):ℝ)
  change B^(b+2)*((m-1).factorial:ℝ) ≤ A^(3*t)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hCA : C ≤ C*t := by nlinarith [Nat.mul_le_mul_left C (show 1 ≤ t by omega)]
  have htA : t ≤ C*t := by nlinarith [Nat.mul_le_mul_right t (show 1 ≤ C by omega)]
  have hA : (1:ℝ) ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ C*t by omega)
  have hBA : B ≤ A := hBC.trans (by dsimp [A]; exact_mod_cast hCA)
  have hf := factorial_cast_le_common_pow (m-1) (C*t) (by dsimp [t] at *; omega)
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ B) hBA (b+2)
  calc
    _ ≤ A^(b+2)*A^(m-1) := mul_le_mul hp hf (by positivity) (by positivity)
    _ = A^(b+2+(m-1)) := (pow_add _ _ _).symm
    _ ≤ A^(3*t) := pow_le_pow_right₀ hA (by dsimp [t]; omega)

/-- The fixed-block record and first-term factorial spend at most five orders. -/
theorem carrier_near_record_budget
    (C m R b : ℕ) (hC : 4 ≤ C) (hm : 1 ≤ m) (hb : b ≤ m+2) :
    let t := R+m+1
    let D := max m (R+1)
    2*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ) ≤ ((C*t:ℕ):ℝ)^(5*t) := by
  let t := R+m+1
  let D := max m (R+1)
  let A : ℝ := ((C*t:ℕ):ℝ)
  change 2*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ) ≤ A^(5*t)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hDt : D ≤ t-1 := by dsimp [D,t]; omega
  have hbt : b ≤ t+1 := by dsimp [t]; omega
  have h4t : 4*t ≤ C*t := Nat.mul_le_mul_right t hC
  have hA : (1:ℝ) ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ C*t by omega)
  have hfront : 2*(b:ℝ) ≤ A := by dsimp [A]; exact_mod_cast (show 2*b ≤ C*t by omega)
  have hbase : (D+3:ℝ) ≤ A := by dsimp [A]; exact_mod_cast (show D+3 ≤ C*t by omega)
  have hpower := pow_le_pow_left₀ (by positivity : 0 ≤ (D+3:ℝ)) hbase (2*b)
  have hf := factorial_cast_le_common_pow D (C*t) (by omega)
  have hfirst : 2*(b:ℝ)*(D+3:ℝ)^(2*b) ≤ A*A^(2*b) :=
    mul_le_mul hfront hpower (by positivity) (by linarith)
  calc
    _ ≤ A*A^(2*b)*A^D := mul_le_mul hfirst hf (by positivity) (by positivity)
    _ = A^(1+2*b+D) := by rw [pow_add, pow_add, pow_one]
    _ ≤ A^(5*t) := pow_le_pow_right₀ hA (by omega)

/-- The actual cusp/genus scale decreases with the retained deficit order. -/
theorem cusp_genus_scale_mono
    (g n D r : ℕ) (hg : 0 < g) (hng : n+1 ≤ g) (hrD : r ≤ D) :
    (n+1:ℝ)^(D+1)/(g:ℝ)^D ≤ (n+1:ℝ)^(r+1)/(g:ℝ)^r := by
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have hsr : (n+1:ℝ) ≤ g := by exact_mod_cast hng
  have hq : ((n+1:ℝ)/(g:ℝ))^(D-r) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hgr).mpr hsr)
  have hid : (n+1:ℝ)^(D+1)/(g:ℝ)^D =
      ((n+1:ℝ)^(r+1)/(g:ℝ)^r)*((n+1:ℝ)/(g:ℝ))^(D-r) := by
    rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add,
      show r+1+(D-r)=D+1 by omega, show r+(D-r)=D by omega]
  rw [hid]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (n+1:ℝ)^(r+1)/(g:ℝ)^r by positivity)

#print axioms carrier_volume_prefactor_budget
#print axioms carrier_near_record_budget
#print axioms cusp_genus_scale_mono
end WP.V5.Spectral.RawFollowup
