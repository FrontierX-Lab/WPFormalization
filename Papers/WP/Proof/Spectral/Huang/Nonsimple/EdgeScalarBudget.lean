import Mathlib

noncomputable section
namespace WP.V5.Spectral.RetainedProof

/-- Pure edge/support scalar absorption. The constant precedes all orders,
support lengths, complexities and actual edge counts. -/
theorem edge_support_scalar_budget (K:ℝ)(hK:1 ≤ K) :
    ∃D:ℕ,8 ≤ D ∧ ∀(ρ m e:ℕ)(T:ℝ),1 ≤ ρ → 0 ≤ T → T ≤ ρ →
      m ≤ ρ → e ≤ ρ+1 →
      K*(m:ℝ)*(1+T)*(1+2*T)^(2*ρ)*(2*T)^e ≤
        ((D*ρ:ℕ):ℝ)^(D*ρ) := by
  obtain ⟨D₀,hD₀⟩ := exists_nat_ge K
  let D := max 8 D₀
  refine ⟨D,le_max_left _ _,?_⟩
  intro ρ m e T hρ hT hTρ hm he
  let b:ℝ := (D*ρ:ℕ)
  have hD : 8 ≤ D := le_max_left _ _
  have hDb : (D:ℝ) ≤ b := by
    dsimp [b]
    exact_mod_cast (show D ≤ D*ρ by nlinarith)
  have hK0 : 0 ≤ K := by linarith
  have hb : 1 ≤ b := by dsimp [b];exact_mod_cast (show 1 ≤ D*ρ by nlinarith)
  have hKb : K ≤ b := hD₀.trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hDb)
  have hmR : (m:ℝ) ≤ ρ := by exact_mod_cast hm
  have hDR : (8:ℝ) ≤ D := by exact_mod_cast hD
  have hρR : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hmb : (m:ℝ) ≤ b := by dsimp [b];push_cast;nlinarith
  have h1b : 1+T ≤ b := by dsimp [b];push_cast;nlinarith
  have h2b : 1+2*T ≤ b := by dsimp [b];push_cast;nlinarith
  have hTb : 2*T ≤ b := by linarith
  have hpow₁ := pow_le_pow_left₀ (by linarith : (0:ℝ)≤1+2*T) h2b (2*ρ)
  have hpow₂ := pow_le_pow_left₀ (by linarith : (0:ℝ)≤2*T) hTb e
  have hfirst : K*(m:ℝ)*(1+T) ≤ b^3 := by
    calc
      _ ≤ b*b*b := mul_le_mul (mul_le_mul hKb hmb (Nat.cast_nonneg _) (by linarith)) h1b
        (by linarith) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ b^3*b^(2*ρ)*b^e := mul_le_mul
      (mul_le_mul hfirst hpow₁ (by positivity) (by positivity)) hpow₂ (by positivity) (by positivity)
    _ = b^(3+2*ρ+e) := by rw [←pow_add,←pow_add]
    _ ≤ b^(D*ρ) := pow_le_pow_right₀ hb (by nlinarith)

end WP.V5.Spectral.RetainedProof
