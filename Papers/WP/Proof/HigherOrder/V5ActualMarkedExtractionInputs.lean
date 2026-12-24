import Papers.WP.Proof.HigherOrder.V5ActualFullMarkedG1

/-! The frozen complete FE12 theorem produces the same analytic marked
coefficient family and actual relative remainder consumed by extraction.
The zero coefficient is normalized globally without changing any real jet. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma actual_marked_extraction_inputs (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B c H : ℝ),
      IsOpen Ω ∧ (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
      0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      (∀ j, AnalyticOnNhd ℂ (f j) Ω) ∧ (∀ z, f 0 z = 1) ∧
      (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) = (markedCoefficient P p j Y : ℂ)) ∧
      (∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ)) ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c * (complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.pi * markedF P g p (XR Y) / markedModel g p Y -
          ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y / (complexity g p : ℝ)^j| ≤
          C * B^(K+1) * ((K+1).factorial : ℝ) / (complexity g p : ℝ)^(K+1)) := by
  obtain ⟨C, B, c, H, hC, hB, hc, hH, hpair, hrel, _hlog, _hopt⟩ :=
    actual_full_marked_expansion P p hp
  obtain ⟨Ω, a, L, hΩ, hcover, hhol, hrest, hbound⟩ := hpair
  let f : ℕ → ℂ → ℂ := fun j z => if j = 0 then 1 else L j z
  have hC' : 0 < C+1 := by linarith
  refine ⟨Ω, f, C+1, B, c, H, hΩ, hcover, hC', hB, hc, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [f, ite_true]
      exact analyticOnNhd_const
    · simpa only [f, ite_eq_right hj] using (hhol j).2
  · intro z
    simp [f]
  · intro j Y hY
    by_cases hj : j = 0
    · subst j
      simp [f, markedCoefficient_zero]
    · simpa only [f, ite_eq_right hj] using (hrest j Y hY).2
  · intro j z hz
    by_cases hj : j = 0
    · subst j
      simp only [f, ite_true, norm_one, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      linarith
    · have he : ‖L j z‖ ≤ C * B^j * (j.factorial : ℝ) :=
        (le_add_of_nonneg_left (norm_nonneg (a j z))).trans (hbound j z hz)
      have hm : C * B^j * (j.factorial : ℝ) ≤ (C+1) * B^j * (j.factorial : ℝ) := by
        gcongr
        linarith
      simpa only [f, ite_eq_right hj] using he.trans hm
  · intro g K hg hK Y hY
    exact (hrel g K hg hK Y hY).trans
      (marked_gevrey_one_majorant_mono C B (C+1) B _ (K+1) hB.le hC'.le
        (by linarith) le_rfl (hH.trans_le hg))

end WP.HigherOrder.V5
