import Papers.WP.Proof.Comparison.V5Foundations.ActualHarmonicModelScaling
import Papers.WP.Proof.Marked.Positivity
/-! Source H.44, retaining the sharper logarithmic-square lower exponent. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsProof
open Set Real

theorem one_boundary_bracket_comparison_proved (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 1 ≤ G ∧ ∀ g ≥ G, ∀ k : ℕ, k ≤ 3*g-2 →
      Real.exp (-C*(Real.log ((g:ℝ)+1))^2) ≤ mixedBracket P g [k]/
        ((4:ℝ)^([k].sum)*3^(complexity g [k].length)*Gamma (complexity g [k].length)/(4:ℝ)^g*
          (2*Real.pi^2)^(deficit g [k])*
            realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g [k].length)) (deficit g [k])) ∧
      mixedBracket P g [k]/
        ((4:ℝ)^([k].sum)*3^(complexity g [k].length)*Gamma (complexity g [k].length)/(4:ℝ)^g*
          (2*Real.pi^2)^(deficit g [k])*
            realCoeff (fun z : ℂ => (H 0 z)⁻¹^(complexity g [k].length)) (deficit g [k])) ≤
        Real.exp (C*Real.sqrt g) := by
  obtain ⟨C,hC,hb⟩ := harmonic_comparison P 1 (by norm_num)
  refine ⟨4*C,by positivity,1,le_rfl,?_⟩
  intro g hg k hk
  have hs : Stable g 1 := by unfold Stable;omega
  have hd : [k].sum ≤ dimension g 1 := by simp only [List.sum_singleton,dimension];omega
  have hs' : Stable g [k].length := hs
  have he : (complexity g 1:ℝ)+1 = 2*(g:ℝ) := by
    have hn : complexity g 1+1=2*g := by unfold complexity;omega
    exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log ((g:ℝ)+1) := Real.log_nonneg (by have hx : (0:ℝ) ≤ g := Nat.cast_nonneg g; linarith)
  have hhlog0 : 0 ≤ Real.log ((complexity g 1:ℝ)+1) := Real.log_nonneg (by have hx : (0:ℝ) ≤ complexity g 1 := Nat.cast_nonneg _; linarith)
  have hlog : Real.log ((complexity g 1:ℝ)+1) ≤ 2*Real.log ((g:ℝ)+1) := by
    calc
      _ ≤ Real.log (((g:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := Real.log_pow _ _
  have hlog2 : (Real.log ((complexity g 1:ℝ)+1))^2 ≤
      4*(Real.log ((g:ℝ)+1))^2 := by nlinarith
  have hsqrt : Real.sqrt (complexity g 1:ℝ) ≤ 2*Real.sqrt (g:ℝ) := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg g)
    have hsqh := Real.sq_sqrt (Nat.cast_nonneg (complexity g 1))
    have h0 := Real.sqrt_nonneg (g:ℝ)
    have hh0 := Real.sqrt_nonneg (complexity g 1:ℝ)
    nlinarith
  have ht := hb g [k] rfl hs hd 0 ⟨le_rfl,y₀_pos.le⟩
  have hratio : 0 < ratio P g [k] 0 :=
    div_pos (normalized_pos_valid_nonempty P g [k] (by simp) hs' hd 0 ⟨le_rfl,y₀_pos.le⟩)
      (model_pos g [k] 0 hs' ⟨le_rfl,y₀_pos.le⟩)
  rw [wp_harmonic_ratio_exact P g [k] hs' hd]
  constructor
  · rw [←Real.exp_log hratio]
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_left hlog2 hC.le
    nlinarith [ht.1]
  · rw [←Real.exp_log hratio]
    apply Real.exp_le_exp.mpr
    have hu := mul_le_mul_of_nonneg_left hsqrt hC.le
    have hnonneg := mul_nonneg hC.le (Real.sqrt_nonneg (g:ℝ))
    nlinarith [ht.2]

end WP.V5.FoundationsProof
