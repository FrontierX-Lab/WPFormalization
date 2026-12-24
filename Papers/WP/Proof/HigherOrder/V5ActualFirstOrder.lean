import Papers.WP.Proof.HigherOrder.V5ExponentialRemainderNumerics
import Papers.WP.Proof.Marked.LinearGenusFirstOrder
import Papers.WP.Proof.Marked.UniformCorrectionBounds
import Papers.WP.Proof.HigherOrder.FiniteRemainderAlgebra
import Papers.WP.Proof.HigherOrder.Triangular

/-! The actual L=1 base at all marking counts, including invalid tuples.
The growing-marking first-order theorem is used only in its proved range;
outside that range the exact uniform bounds suffice. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_first_order_exponential (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p → 1 ≤ complexity g p →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      (∀ d : List ℕ, d.length = p →
        |profile P g d Y - 1| ≤ C * ((p : ℝ) + 1) / (complexity g p : ℝ) * Real.exp (σ * d.sum)) ∧
      |cuspCorrection P g p Y - 1| + |genusCorrection P g p Y - 1| ≤
        C * ((p : ℝ) + 1) / (complexity g p : ℝ) := by
  obtain ⟨η, C₀, hη, hη1, hC₀, hfirst⟩ := WP.linear_marking_first_order P
  obtain ⟨X, hX, hbound⟩ := WP.scalar_corrections_abs_uniform P
  obtain ⟨Cq, hCq, hquad⟩ := quadratic_degree_exponential_bound σ hσ
  let C := C₀ * Cq + C₀ + (X + 2) / η + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hXη : 0 ≤ (X + 2) / η := by positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; nlinarith
  have hCqC : C₀ * Cq ≤ C := by dsimp [C]; linarith
  have hXηC : (X + 2) / η ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro g p hp hs hh Y hY
  have hhR : (0 : ℝ) < complexity g p := by exact_mod_cast (show 0 < complexity g p by omega)
  have hp1 : 0 ≤ (p : ℝ) + 1 := by positivity
  by_cases hsmall : (p : ℝ) ≤ η * (complexity g p : ℝ)
  · have hf := hfirst g p hp hs hsmall Y hY
    constructor
    · intro d hd
      obtain ⟨hn, he⟩ := hf.1 d hd
      have habs : |profile P g d Y - 1| = 1 - profile P g d Y := by rw [abs_sub_comm, abs_of_nonneg hn]
      rw [habs]
      have hpol : (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) ≤ ((p : ℝ) + 1) * ((d.sum : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d.sum, Nat.cast_nonneg (α := ℝ) p,
          mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (sq_nonneg (d.sum : ℝ))]
      calc
        _ ≤ C₀ * (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ) := he.trans (min_le_right _ _)
        _ ≤ C₀ * (((p : ℝ) + 1) * ((d.sum : ℝ) + 1) ^ 2) / (complexity g p : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hpol hC₀.le]) hhR.le
        _ ≤ C₀ * (((p : ℝ) + 1) * (Cq * Real.exp (σ * d.sum))) / (complexity g p : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hquad d.sum) hp1) hC₀.le) hhR.le
        _ = (C₀ * Cq) * ((p : ℝ) + 1) / (complexity g p : ℝ) * Real.exp (σ * d.sum) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCqC hp1) hhR.le) (Real.exp_pos _).le
    · exact hf.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C hp1) hhR.le)
  · have hηh : η * (complexity g p : ℝ) ≤ p := le_of_lt (lt_of_not_ge hsmall)
    have hone : (1 : ℝ) ≤ ((p : ℝ) + 1) / (η * (complexity g p : ℝ)) :=
      (le_div_iff₀ (mul_pos hη hhR)).mpr (by linarith)
    have hx1 : 1 ≤ (X + 2) / η * ((p : ℝ) + 1) / (complexity g p : ℝ) := by
      have hX1 : 1 ≤ X + 2 := by linarith
      have hm := mul_le_mul hX1 hone (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ X + 2)
      convert hm using 1 <;> ring
    have hx2 : X + 2 ≤ (X + 2) / η * ((p : ℝ) + 1) / (complexity g p : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hone (by linarith : 0 ≤ X + 2)
      convert hm using 1 <;> ring
    have hcoef : (X + 2) / η * ((p : ℝ) + 1) / (complexity g p : ℝ) ≤
        C * ((p : ℝ) + 1) / (complexity g p : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXηC hp1) hhR.le
    constructor
    · intro d hd
      have hd1 : 1 ≤ d.length := by omega
      have hs' : Stable g d.length := by simpa only [hd] using hs
      obtain ⟨hn, hu⟩ := (profile_monotone P g d hs' 0 (by omega) Y hY).2
      have habs : |profile P g d Y - 1| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have he : 1 ≤ Real.exp (σ * d.sum) := Real.one_le_exp (by positivity)
      exact habs.trans ((hx1.trans hcoef).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * ((p : ℝ) + 1) / (complexity g p : ℝ))))
    · have hb := hbound g p hp hs Y hY
      have hc : |cuspCorrection P g p Y - 1| ≤ |cuspCorrection P g p Y| + 1 := by simpa using abs_sub (cuspCorrection P g p Y) 1
      have hg : |genusCorrection P g p Y - 1| ≤ |genusCorrection P g p Y| + 1 := by simpa using abs_sub (genusCorrection P g p Y) 1
      exact (show |cuspCorrection P g p Y - 1| + |genusCorrection P g p Y - 1| ≤ X + 2 by linarith).trans (hx2.trans hcoef)

#print axioms actual_first_order_exponential
end WP.HigherOrder.V5
