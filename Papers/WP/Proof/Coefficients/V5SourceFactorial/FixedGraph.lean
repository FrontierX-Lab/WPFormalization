import Papers.WP.Proof.Coefficients.V5SourceFactorial.ActualProfile
import Papers.WP.Proof.Coefficients.V5SourceFactorial.GraphGuards

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SourceFactorial
open Set WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- Fixed-source-pattern specialization. Every finite factorial guard and the
signed source D are derived from connectedness, the exact slot count and the
computed Euler deficit. All genus/x dependence is displayed explicitly. -/
theorem fixed_graph_stable_profile (P : PsiTheory)
    (h₀ k σ u v w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hslots : (∑ i, p i) + u + 2*v + 2*σ = k)
    (hconnected : u+v+w+c ≤ k-σ+1) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : ℕ,
      2*fixedGraphGenusDeficit h₀ k σ (u+v+w) c + 3*w + 2 ≤ g →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      stableGenusValue P w (g-fixedGraphGenusDeficit h₀ k σ (u+v+w) c) p x /
          markedF P g 1 x ≤
        B * (Z (inverseY x))^(2*(h₀ : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u : ℤ)) *
          Real.rpow (r (inverseY x)) (((k : ℝ)-2*(σ : ℝ)-(u : ℝ)-2*(v : ℝ)-1)/2) *
            (g : ℝ)^(2*(c : ℤ)-2*(h₀ : ℤ)-(k : ℤ)+(u : ℤ)-(w : ℤ)) := by
  obtain ⟨A,C,hA,hC,hbound⟩ := actual_parent_polynomial_profile P
  let d := fixedGraphGenusDeficit h₀ k σ (u+v+w) c
  let B := A * C^w * (4 : ℝ)^d * (Real.sqrt (w : ℝ) * (3 : ℝ)^w)
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos (mul_pos (mul_pos hA (pow_pos hC _)) (by positivity))
      (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < w by omega))) (by positivity))
  refine ⟨B,hB,?_⟩
  intro g hg x hx
  have hguards := fixed_graph_range_and_deficit h₀ k σ u v w c p hc hw hslots hconnected g hg
  dsimp only at hguards
  let H := totalComplexity w (g-d) p
  have hd : (complexity g 1 : ℤ)-(H : ℤ) =
      2*(h₀ : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u : ℤ) := hguards.2.2.2.2
  have hpow : 1-((complexity g 1 : ℤ)-(H : ℤ))-(w : ℤ) =
      2*(c : ℤ)-2*(h₀ : ℤ)-(k : ℤ)+(u : ℤ)-(w : ℤ) := by rw [hd];ring
  have hgenus : (g : ℤ)-((g-d : ℕ) : ℤ) = (d : ℤ) := by
    rw [Int.ofNat_sub (by dsimp only [d];omega)]
    omega
  have hslotsR := congrArg (fun n : ℕ => (n : ℝ)) hslots
  push_cast at hslotsR
  have hmark : (((∑ i, p i : ℕ) : ℝ)-1)/2 =
      ((k : ℝ)-2*(σ : ℝ)-(u : ℝ)-2*(v : ℝ)-1)/2 := by
    push_cast
    linarith
  have hb := hbound g w (g-d) p hguards.1 hp hguards.2.1 hguards.2.2.1 hguards.2.2.2.1 x hx
  change stableGenusValue P w (g-d) p x / markedF P g 1 x ≤ _
  change stableGenusValue P w (g-d) p x / markedF P g 1 x ≤
    A * C^w * endpointFactor g w (g-d) p x * (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
      (g : ℝ)^(1-((complexity g 1 : ℤ)-(H : ℤ))-(w : ℤ)) at hb
  unfold endpointFactor at hb
  rw [hgenus,zpow_natCast,hmark,hpow] at hb
  change stableGenusValue P w (g-d) p x / markedF P g 1 x ≤
    A * C^w * ((4 : ℝ)^d * (Z (inverseY x))^((complexity g 1 : ℤ)-(H : ℤ)) *
      Real.rpow (r (inverseY x)) (((k : ℝ)-2*(σ : ℝ)-(u : ℝ)-2*(v : ℝ)-1)/2)) *
        (Real.sqrt (w : ℝ) * (3 : ℝ)^w) *
          (g : ℝ)^(2*(c : ℤ)-2*(h₀ : ℤ)-(k : ℤ)+(u : ℤ)-(w : ℤ)) at hb
  rw [hd] at hb
  simpa only [B,mul_assoc,mul_left_comm,mul_comm] using hb

end WP.V5.Stage1.SourceFactorial
