import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.PositiveCuspNodeBounds
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.MomentSampleGenus

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CoefficientComposite
open WP.V5.Spectral.ZeroCuspTransfer Polynomial Finset

/-- Transfer the common first i+1 positive cusp node bounds to every
nonnegative cusp count. The power of n+1 is exactly i. -/
theorem coefficient_cusp_growth_from_moment_nodes_at (c C₀ Q i n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hxn : x ≤ n)
    (hc : 2 ≤ c) (hC₀ : 32 * c ≤ C₀) (hQ : 1 ≤ Q) (hi : 2 ≤ i)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hScale : 2 * (M + 1) ≤ C₀)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ i)
    (hNodes : ∀ k ∈ Icc 1 (i + 1), |p.eval (k : ℝ)| ≤
      (2 * (momentSampleGenus c Q i : ℝ) * (Q + i : ℝ) ^ 2) ^ i * (2 * ((M + 1) * N))) :
    |p.eval x| ≤ (n + 1 : ℝ) ^ i * (((C₀ * (Q + i) : ℕ) : ℝ) ^ ((2 * c + 8) * i)) * N := by
  let t := Q + i
  let a : ℝ := (C₀ * t : ℕ)
  let K := momentSampleGenus c Q i
  let R := 2 * (K : ℝ) * (t : ℝ) ^ 2
  let S := 2 * (M + 1)
  have hC : 2 ≤ C₀ := by omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hCa : (C₀ : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast (Nat.le_mul_of_pos_right C₀ (show 0 < t by omega))
  have hta : (t : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast (Nat.le_mul_of_pos_left t (show 0 < C₀ by omega))
  have ha : 1 ≤ a := htR.trans hta
  have ha2 : 2 ≤ a := (by exact_mod_cast hC : (2 : ℝ) ≤ C₀).trans hCa
  have hK : (K : ℝ) ≤ a ^ (2 * (c + 1)) := by
    have h₁ : Q + i + 1 ≤ 2 * t := by dsimp [t]; omega
    have h₂ : i + 2 ≤ 2 * t := by dsimp [t]; omega
    have h₃ : 32 * c ≤ C₀ ^ 2 := hC₀.trans (by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega))
    have hCoeff : 8 * (c * (Q + i + 1) * (i + 2)) ≤ (C₀ * t) ^ 2 := by
      calc
        _ ≤ 8 * (c * (2 * t) * (2 * t)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂)
        _ = (32 * c) * t ^ 2 := by ring
        _ ≤ C₀ ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ h₃
        _ = _ := (mul_pow _ _ _).symm
    have hNat := Nat.pow_le_pow_left hCoeff (c + 1)
    rw [← pow_mul] at hNat
    dsimp [K, a, momentSampleGenus]
    exact_mod_cast hNat
  have hR : R ≤ a ^ (2 * (c + 1) + 3) := by
    have h₁ : (t : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hta 2
    have h₂ : 2 * (K : ℝ) ≤ a * a ^ (2 * (c + 1)) := mul_le_mul ha2 hK (by positivity) (by linarith)
    calc
      _ ≤ (a * a ^ (2 * (c + 1))) * a ^ 2 :=
        mul_le_mul h₂ h₁ (by positivity) (by positivity)
      _ = _ := by
        rw [show 2 * (c + 1) + 3 = (1 + 2 * (c + 1)) + 2 by omega, pow_add, pow_add, pow_one]
  have hRi := pow_le_pow_left₀ (by positivity : 0 ≤ R) hR i
  have hS : S ≤ a ^ i := hScale.trans (hCa.trans (le_self_pow₀ ha (by omega)))
  have hCp : (i + 1 : ℝ) ^ (i + 1) ≤ a ^ (2 * i) := by
    have h₁ : (i + 1 : ℝ) ≤ t := by exact_mod_cast (show i + 1 ≤ t by dsimp [t]; omega)
    exact (pow_le_pow_left₀ (by positivity) (h₁.trans hta) (i + 1)).trans
      (pow_le_pow_right₀ ha (by omega))
  let B := R ^ i * (S * N)
  have hB : 0 ≤ B := by dsimp [B, R, S]; positivity
  have hRaw := polynomial_bound_from_positive_nodes_at p i n x hx hxn hp B hB (by
    intro k hk
    simpa only [B, R, S, K, t, Nat.cast_add, mul_assoc] using hNodes k hk)
  calc
    _ ≤ (n + 1 : ℝ) ^ i * (i + 1 : ℝ) ^ (i + 1) * B := hRaw
    _ = (n + 1 : ℝ) ^ i * (((i + 1 : ℝ) ^ (i + 1) * R ^ i) * S) * N := by dsimp [B]; ring
    _ ≤ (n + 1 : ℝ) ^ i * ((a ^ (2 * i) * (a ^ (2 * (c + 1) + 3)) ^ i) * a ^ i) * N := by
      apply mul_le_mul_of_nonneg_right _ hN
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul (mul_le_mul hCp hRi (by positivity) (by positivity)) hS
        (by dsimp [S]; positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      rw [show 2 * i + (2 * (c + 1) + 3) * i + i = (2 * c + 8) * i by ring]

/-- Transfer the common first i+1 positive cusp node bounds to every
nonnegative cusp count. The power of n+1 is exactly i. -/
theorem coefficient_cusp_growth_from_moment_nodes (c C₀ Q i n : ℕ)
    (hc : 2 ≤ c) (hC₀ : 32 * c ≤ C₀) (hQ : 1 ≤ Q) (hi : 2 ≤ i)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hScale : 2 * (M + 1) ≤ C₀)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ i)
    (hNodes : ∀ k ∈ Icc 1 (i + 1), |p.eval (k : ℝ)| ≤
      (2 * (momentSampleGenus c Q i : ℝ) * (Q + i : ℝ) ^ 2) ^ i * (2 * ((M + 1) * N))) :
    |p.eval (n : ℝ)| ≤ (n + 1 : ℝ) ^ i * (((C₀ * (Q + i) : ℕ) : ℝ) ^ ((2 * c + 8) * i)) * N := by
  exact coefficient_cusp_growth_from_moment_nodes_at c C₀ Q i n n
    (Nat.cast_nonneg _) le_rfl hc hC₀ hQ hi M N hM hN hScale p hp hNodes

end WP.V5.Spectral.CoefficientComposite
