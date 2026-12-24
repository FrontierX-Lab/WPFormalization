import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RetainedProof
open Real

theorem retained_record_cost_budget (B : ℝ) (c : ℕ) (hB : 1 ≤ B) (hc : 2 ≤ c) :
  ∃ D : ℕ, 8 ≤ D ∧ 2*c ≤ D ∧
    ∀ ρ R δ H b : ℕ,
      1 ≤ ρ → R+1 ≤ ρ → δ ≤ R → H ≤ R+1 → b ≤ ρ+1 →
      (B^δ*(δ.factorial:ℝ)*
        (((c*(R-δ+H+δ+1):ℕ):ℝ)^(c*(R-δ+1)))) *
          ((b:ℝ)*(R+3:ℝ)^(2*b)) ≤
        (((D*ρ:ℕ):ℝ)^(D*ρ)) := by
  obtain ⟨D₀,hD₀⟩ := exists_nat_gt B
  let D := max 8 (max (2*c) (max (c+5) D₀))
  have hD8 : 8 ≤ D := by dsimp [D]; omega
  have hD2 : 2*c ≤ D := by dsimp [D]; omega
  have hDc : c+5 ≤ D := by dsimp [D]; omega
  have hD0 : D₀ ≤ D := by dsimp [D]; omega
  have hBD : B ≤ (D:ℝ) := hD₀.le.trans (by exact_mod_cast hD0)
  refine ⟨D,hD8,hD2,?_⟩
  intro ρ R δ H b hρ hR hδ hH hb
  let A : ℝ := ((D*ρ:ℕ):ℝ)
  have hDA : D ≤ D*ρ := Nat.le_mul_of_pos_right _ (by omega)
  have hρA : ρ ≤ D*ρ := Nat.le_mul_of_pos_left _ (by omega)
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ D*ρ by omega)
  have hBA : B ≤ A := hBD.trans (by dsimp [A]; exact_mod_cast hDA)
  have hδA : δ ≤ D*ρ := by omega
  have hf : (δ.factorial:ℝ) ≤ A^δ := by
    have ht : (δ.factorial:ℝ) ≤ (δ:ℝ)^δ := by exact_mod_cast Nat.factorial_le_pow δ
    exact ht.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [A]; exact_mod_cast hδA) _)
  have hBpow : B^δ ≤ A^δ := pow_le_pow_left₀ (by linarith) hBA _
  have hlength : R-δ+H+δ+1 ≤ 2*ρ := by omega
  have hlocal : c*(R-δ+H+δ+1) ≤ D*ρ := by
    have hi := Nat.mul_le_mul_left c hlength
    have hj := Nat.mul_le_mul_right ρ hD2
    nlinarith
  have hlocalpow : (((c*(R-δ+H+δ+1):ℕ):ℝ)^(c*(R-δ+1))) ≤ A^(c*(R-δ+1)) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [A]; exact_mod_cast hlocal) _
  have hbA : (b:ℝ) ≤ A^1 := by
    simp only [pow_one]
    dsimp [A]
    exact_mod_cast (show b ≤ D*ρ by nlinarith)
  have hRA : (R+3:ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast (show R+3 ≤ D*ρ by nlinarith)
  have hRpow : (R+3:ℝ)^(2*b) ≤ A^(2*b) :=
    pow_le_pow_left₀ (by positivity) hRA _
  have hsub : R-δ+δ=R := Nat.sub_add_cancel hδ
  have he1 : 2*δ+c*(R-δ+1) ≤ c*ρ := by
    have hi := Nat.mul_le_mul_right δ hc
    have hj := Nat.mul_le_mul_left c hR
    nlinarith
  have he2 : 1+2*b ≤ 5*ρ := by omega
  have he : δ+δ+c*(R-δ+1)+(1+2*b) ≤ D*ρ := by
    have hi := Nat.mul_le_mul_right ρ hDc
    nlinarith
  calc
    _ ≤ (A^δ*A^δ*A^(c*(R-δ+1)))*(A^1*A^(2*b)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hBpow hf (by positivity) (by positivity))
        hlocalpow (by positivity) (by positivity))
        (mul_le_mul hbA hRpow (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = A^(δ+δ+c*(R-δ+1)+(1+2*b)) := by rw [←pow_add,←pow_add,←pow_add,←pow_add]
    _ ≤ A^(D*ρ) := pow_le_pow_right₀ hA he

end WP.V5.Spectral.RetainedProof
