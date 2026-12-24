import Papers.WP.Proof.HigherOrder.V5ActualFirstOrder
import Papers.WP.Proof.HigherOrder.V5SingleWeightShift

/-! Local induction predicates for the original actual functions and finite
canonical sums. They introduce no field in PsiTheory and assume no conclusion.
The subsequent producer must prove all four stages. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def ExponentialProfileRemainderBound (P : PsiTheory) (M A σ₁ : ℝ) (L : ℕ) (E : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ A → ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
    1 ≤ complexity g d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
    |profile P g d Y - truncationValue (formalProfile P Y d) L (1 / (complexity g d.length : ℝ))| ≤
      E * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L * Real.exp ((σ₁ + a) * d.sum)

def ExponentialScalarRemainderBound (f : ℕ → ℕ → ℝ → ℝ) (F : ℝ → ℕ → Series)
    (allowed : ℕ → Prop) (M A : ℝ) (L : ℕ) (E : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ A → ∀ g p : ℕ, allowed p → 1 ≤ p → Stable g p →
    1 ≤ complexity g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
    |f g p Y - truncationValue (F Y p) L (1 / (complexity g p : ℝ))| ≤
      E * exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L

def ExponentialRemainderStage (P : PsiTheory) (M A σ₁ : ℝ) (s : Fin 4) (L : ℕ) (E : ℝ) : Prop :=
  match s.val with
  | 0 => ExponentialProfileRemainderBound P M A σ₁ L E
  | 1 => ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A L E
  | 2 => ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M A L E
  | _ => ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => p = 1) M A L E

lemma exponentialRemainderStage_mono (P : PsiTheory) (M A σ₁ : ℝ) (hM : 0 ≤ M)
    (s : Fin 4) (L : ℕ) : Monotone (ExponentialRemainderStage P M A σ₁ s L) := by
  intro E F hEF hE
  fin_cases s
  · intro a ha haA g d hd hs hh Y hY
    exact (hE a ha haA g d hd hs hh Y hY).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEF (pow_nonneg (exponentialOrderScale_nonneg hM ha _ _) _)) (by positivity)) (Real.exp_pos _).le)
  all_goals
    intro a ha haA g p hp' hp hs hh Y hY
    exact (hE a ha haA g p hp' hp hs hh Y hY).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEF
        (pow_nonneg (exponentialOrderScale_nonneg hM ha _ _) _)) (by positivity))

lemma actual_first_order_exponential_stages (P : PsiTheory) (σ₁ : ℝ) (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ M A : ℝ, 0 < A → 2 * A ≤ M → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s 1 C := by
  obtain ⟨C, hC, hfirst⟩ := actual_first_order_exponential P σ₁ hσ₁
  refine ⟨C, hC, ?_⟩
  intro M A hA hMA
  have hM : 0 ≤ M := by linarith
  have hscale (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (p : ℕ) :
      (p : ℝ) + 1 ≤ exponentialOrderScale M a p 1 := by
    have haM : a ≤ M := by linarith
    have hdiv : 1 ≤ M / a := (le_div_iff₀ ha).mpr (by simpa using haM)
    unfold exponentialOrderScale
    simp only [Nat.cast_one, mul_one]
    linarith
  have hP : ExponentialProfileRemainderBound P M A σ₁ 1 C := by
    intro a ha haA g d hd hs hh Y hY
    have hb := (hfirst g d.length hd hs hh Y hY).1 d rfl
    have he : Real.exp (σ₁ * d.sum) ≤ Real.exp ((σ₁ + a) * d.sum) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d.sum])
    have hs' := hscale a ha haA d.length
    have hc : C * ((d.length : ℝ) + 1) / (complexity g d.length : ℝ) ≤
        C * exponentialOrderScale M a d.length 1 / (complexity g d.length : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hC.le) (Nat.cast_nonneg _)
    have hb' := hb.trans (mul_le_mul hc he (Real.exp_pos _).le (div_nonneg (mul_nonneg hC.le (exponentialOrderScale_nonneg hM ha _ _)) (Nat.cast_nonneg _)))
    simpa [truncationValue, formalProfile, profileCoefficient_zero] using hb'
  have hS (allowed : ℕ → Prop) : ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) allowed M A 1 C ∧
      ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) allowed M A 1 C := by
    constructor
    · intro a ha haA g p hp' hp hs hh Y hY
      have hb := (le_add_of_nonneg_right (abs_nonneg _)).trans (hfirst g p hp hs hh Y hY).2
      have hb' := hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hscale a ha haA p) hC.le) (Nat.cast_nonneg _))
      simpa [truncationValue, formalCusp, cuspCoefficient_zero] using hb'
    · intro a ha haA g p hp' hp hs hh Y hY
      have hb := (le_add_of_nonneg_left (abs_nonneg _)).trans (hfirst g p hp hs hh Y hY).2
      have hb' := hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hscale a ha haA p) hC.le) (Nat.cast_nonneg _))
      simpa [truncationValue, formalGenus, genusCoefficient_zero] using hb'
  intro s
  fin_cases s
  · exact hP
  · exact (hS _).1
  · exact (hS _).2
  · exact (hS _).2

#print axioms exponentialRemainderStage_mono
#print axioms actual_first_order_exponential_stages
end WP.HigherOrder.V5
