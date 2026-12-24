import Papers.WP.Proof.HigherOrder.V5ActualFullMarkedG1
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder.Remaining

/-- One actual FE12 family, normalized at order zero, with the original
single-factorial finite-genus remainder produced in the same conclusion. -/
lemma actual_marked_source_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (L : ℕ → ℂ → ℂ) (C B c H : ℝ),
      MarkedGevreyOneFamily P p Ω L C B ∧ 0 < c ∧ 0 < H ∧
      (∀ z : ℂ, L 0 z = 1) ∧
      (∀ g K : ℕ, H ≤ (complexity g p:ℝ) → (K:ℝ) ≤ c*(complexity g p:ℝ) →
        ∀ Y ∈ Ico (0:ℝ) y₀,
        |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
          ∑ s ∈ Finset.range (K+1), markedCoefficient P p s Y/(complexity g p:ℝ)^s| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,hpair,hrel,_hlog,_hopt⟩ := actual_full_marked_expansion P p hp
  obtain ⟨Ω,_a,L,hΩ,hcover,hLa,hLr,hLb⟩ := hpair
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
  refine ⟨Ω,F,C+1,B,c,H,⟨hΩ,hcover,by positivity,hB,hFa,fun z _hz => hF0 z,hFr,hFb⟩,
    hc,hH,hF0,?_⟩
  intro g K hg hK Y hY
  have hh : 0 < (complexity g p:ℝ) := hH.trans_le hg
  exact (hrel g K hg hK Y hY).trans
    (marked_gevrey_one_majorant_mono C B (C+1) B _ (K+1) hB.le (by positivity) (by linarith) le_rfl hh)

end WP.HigherOrder.V5
