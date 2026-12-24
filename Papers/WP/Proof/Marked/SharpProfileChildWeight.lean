import Mathlib.Analysis.SpecialFunctions.Exp

/-! The mixed degree and marking weight is stable under actual recursion
children. Kernel degree increments are paid at a fixed exponential rate
independent of the parent degree. -/

noncomputable section
namespace WP.Analysis

/-- A child of smaller expansion order has at most one new marking. The
marking factor keeps its original exponent, and the kernel shift in degree
is absorbed by one fixed exponential weight. -/
theorem sharp_profile_child_weight (p p' D D' l M : ℝ) (k L : ℕ)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hD : 0 ≤ D) (hD' : 0 ≤ D') (hl : 0 ≤ l)
    (hM : 1 ≤ M) (hk : k + 1 ≤ L) (hpStep : p' ≤ p + 1) (hDStep : D' ≤ D + l) :
    (p'+M*k)^k*(D'+M*k)^(2*k) ≤
      (p+M*L)^k*(D+M*L)^(2*k)*Real.exp (2*l/M) := by
  let X := D+M*(L:ℝ)
  have hM0 : 0 < M := by linarith
  have hkL : (k:ℝ)+1 ≤ L := by exact_mod_cast hk
  have hL : (1:ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hX : 0 < X := by unfold X; nlinarith only [hD,one_le_mul_of_one_le_of_one_le hM hL]
  have hMgap : M*(k:ℝ)+1 ≤ M*(L:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hkL hM0.le
    nlinarith only [hh,hM]
  have hCount : p'+M*(k:ℝ) ≤ p+M*(L:ℝ) := by linarith only [hpStep,hMgap]
  have hSum : D'+M*(k:ℝ) ≤ X+l := by unfold X; linarith only [hDStep,hMgap]
  have hDist : X+l ≤ X*Real.exp (l/X) := by
    have he := mul_le_mul_of_nonneg_left
      (show 1+l/X ≤ Real.exp (l/X) by linarith only [Real.add_one_le_exp (l/X)]) hX.le
    have hh : X*(1+l/X)=X+l := by field_simp [hX.ne']
    exact hh ▸ he
  have hE : ((2*k:ℕ):ℝ)*(l/X) ≤ 2*l/M := by
    have hkX : M*(k:ℝ) ≤ X := by unfold X; linarith only [hMgap,hD]
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hX hM0).mpr
    have h := mul_le_mul_of_nonneg_right hkX (show 0 ≤ 2*l by positivity)
    nlinarith only [h]
  calc
    _ ≤ (p+M*L)^k*(X*Real.exp (l/X))^(2*k) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hCount _)
      (pow_le_pow_left₀ (by positivity) (hSum.trans hDist) _)
      (by positivity) (by positivity)
    _ = (p+M*L)^k*X^(2*k)*Real.exp (((2*k:ℕ):ℝ)*(l/X)) := by
      rw [mul_pow, Real.exp_nat_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)

/-- Multiplying an adjacent child error by its actual linear count of
merger and handle terms increases the marking power by one and leaves one
less degree power than the full profile estimate. -/
theorem sharp_profile_neighbor_count (p D l M : ℝ) (L : ℕ)
    (hp : 0 ≤ p) (hD : 0 ≤ D) (hl : 0 ≤ l) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    (2*D+p+2*l+1)*(p+M*L)^(L-1)*(D+M*L)^(2*(L-1)) ≤
      (2*l+4)*(p+M*L)^L*(D+M*L)^(2*L-1) := by
  let K := p+M*(L:ℝ)
  let X := D+M*(L:ℝ)
  have hLM : 1 ≤ M*(L:ℝ) := one_le_mul_of_one_le_of_one_le hM (by exact_mod_cast hL)
  have hK : 1 ≤ K := by unfold K; linarith only [hp,hLM]
  have hX : 1 ≤ X := by unfold X; linarith only [hD,hLM]
  have hKX : 1 ≤ K*X := one_le_mul_of_one_le_of_one_le hK hX
  have hpK : p ≤ K := by unfold K; linarith only [hLM]
  have hDX : D ≤ X := by unfold X; linarith only [hLM]
  have hp' : p ≤ K*X := hpK.trans (le_mul_of_one_le_right (by linarith) hX)
  have hD' : D ≤ K*X := hDX.trans (le_mul_of_one_le_left (by linarith) hK)
  have hMass : 2*D+p+2*l+1 ≤ (2*l+4)*(K*X) := by
    have hl' := mul_le_mul_of_nonneg_left hKX (show 0 ≤ 2*l+1 by positivity)
    nlinarith only [hp',hD',hl']
  change (2*D+p+2*l+1)*K^(L-1)*X^(2*(L-1)) ≤ (2*l+4)*K^L*X^(2*L-1)
  calc
    _ ≤ ((2*l+4)*(K*X))*K^(L-1)*X^(2*(L-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass (pow_nonneg (by linarith) _))
        (pow_nonneg (by linarith) _)
    _ = (2*l+4)*(K^(L-1)*K)*(X^(2*(L-1))*X) := by ring
    _ = _ := by
      rw [← pow_succ, ← pow_succ, show L-1+1 = L by omega, show 2*(L-1)+1 = 2*L-1 by omega]

end WP.Analysis
