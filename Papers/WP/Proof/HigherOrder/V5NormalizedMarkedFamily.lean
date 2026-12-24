import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder.Remaining

lemma actual_normalized_marked_gevrey_one_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (C B : ℝ),
      MarkedGevreyOneFamily P p Ω L C B ∧ ∀ z : ℂ, L 0 z = 1 := by
  obtain ⟨C,B,hC,hB,Ω,_a,L,hΩ,hcover,hLa,hLr,hLb⟩ := markedCoefficient_common_complex_gevrey_one P p hp
  let F : ℕ → ℂ → ℂ := fun j z => if j=0 then 1 else L j z
  have hFa : ∀ j, AnalyticOnNhd ℂ (F j) Ω := by
    intro j
    by_cases hj : j=0
    · simp only [F,hj,ite_true];exact analyticOnNhd_const
    · simpa only [F,ite_eq_right hj] using (hLa j).2
  have hFr : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → F j Y = (markedCoefficient P p j Y:ℂ) := by
    intro j Y hY
    by_cases hj : j=0
    · subst j;simp [F,markedCoefficient_zero]
    · simpa only [F,ite_eq_right hj] using (hLr j Y hY).2
  have hFb : ∀ j z, z ∈ Ω → ‖F j z‖ ≤ (C+1)*B^j*(j.factorial:ℝ) := by
    intro j z hz
    by_cases hj : j=0
    · subst j
      simp only [F,ite_true,norm_one,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
      linarith
    · have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (hLb j z hz)
      simp only [F,ite_eq_right hj]
      exact hb.trans (by nlinarith [mul_nonneg (pow_nonneg hB.le j) (Nat.cast_nonneg (α := ℝ) j.factorial)])
  have hF0 : ∀ z : ℂ, F 0 z = 1 := by intro z;simp only [F,ite_true]
  exact ⟨Ω,F,C+1,B,⟨hΩ,hcover,by positivity,hB,hFa,fun z hz => hF0 z,hFr,hFb⟩,hF0⟩

end WP.HigherOrder.V5
