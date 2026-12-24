import Papers.WP.Proof.HigherOrder.V5ActualRecursiveG1Specifications

/-! One common domain and one common choice of C/B/natural scale for both
actual C1 coefficients and complete C2 remainders. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma natural_order_scale_bound_mono (C B C' B' : ℝ) (m m' p j : ℕ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hCC' : C ≤ C') (hBB' : B ≤ B') (hmm' : m ≤ m') :
    C * B ^ j * ((p + m * j : ℕ) : ℝ) ^ j ≤ C' * B' ^ j * ((p + m' * j : ℕ) : ℝ) ^ j := by
  have hbase : ((p + m * j : ℕ) : ℝ) ≤ ((p + m' * j : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right j hmm') p
  exact mul_le_mul (mul_le_mul hCC' (pow_le_pow_left₀ hB hBB' j) (pow_nonneg hB j)
    (hC.trans hCC'))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase j) (pow_nonneg (Nat.cast_nonneg _) j)
    (mul_nonneg (hC.trans hCC') (pow_nonneg (hB.trans hBB') j))

lemma actual_recursive_coefficient_spec_mono (P : PsiTheory) (σ : ℝ) (Ω : Set ℂ)
    (C B C' B' : ℝ) (m m' : ℕ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hCC' : C ≤ C') (hBB' : B ≤ B') (hmm' : m ≤ m')
    (h : ActualRecursiveCoefficientSpec P σ Ω C B m) : ActualRecursiveCoefficientSpec P σ Ω C' B' m' := by
  obtain ⟨hΩ, hsub, hcover, hpa, hsa, hpr, hsr, hp, hs⟩ := h
  refine ⟨hΩ, hsub, hcover, hpa, hsa, hpr, hsr, ?_, ?_⟩
  · intro j d hd z hz
    exact (hp j d hd z hz).trans (mul_le_mul_of_nonneg_right
      (natural_order_scale_bound_mono C B C' B' m m' d.length j hC hB hCC' hBB' hmm') (Real.exp_pos _).le)
  · intro j p hp' z hz
    exact (hs j p hp' z hz).trans (natural_order_scale_bound_mono C B C' B' m m' p j hC hB hCC' hBB' hmm')

lemma actual_recursive_remainder_spec_mono (P : PsiTheory) (σ : ℝ)
    (C B C' B' : ℝ) (m m' : ℕ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hCC' : C ≤ C') (hBB' : B ≤ B') (hmm' : m ≤ m')
    (h : ActualRecursiveRemainderSpec P σ C B m) : ActualRecursiveRemainderSpec P σ C' B' m' := by
  obtain ⟨hp, hs⟩ := h
  constructor
  · intro g d hd hstable L hL Y hY
    exact (hp g d hd hstable L hL Y hY).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (natural_order_scale_bound_mono C B C' B' m m' d.length L hC hB hCC' hBB' hmm') (by positivity)) (Real.exp_pos _).le)
  · intro g p hp' hstable L hL Y hY
    exact (hs g p hp' hstable L hL Y hY).trans (div_le_div_of_nonneg_right
      (natural_order_scale_bound_mono C B C' B' m m' p L hC hB hCC' hBB' hmm') (by positivity))

theorem actual_recursive_gevrey_one (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log mergerKernelRadius) :
    ∃ (Ω : Set ℂ) (C B : ℝ) (m : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ m ∧
      ActualRecursiveCoefficientSpec P σ Ω C B m ∧ ActualRecursiveRemainderSpec P σ C B m := by
  obtain ⟨Ω, Cc, Bc, mc, hCc, hBc, hmc, hc⟩ := selected_actual_recursive_coefficient_spec P σ hσ hσρ
  obtain ⟨Cr, Br, mr, hCr, hBr, hmr, hr⟩ := actual_recursive_gevrey_one_remainders P σ hσ hσρ
  let C := Cc + Cr
  let B := Bc + Br
  let m := max mc mr
  refine ⟨Ω, C, B, m, by dsimp [C]; positivity, by dsimp [B]; positivity, hmc.trans (le_max_left _ _), ?_, ?_⟩
  · exact actual_recursive_coefficient_spec_mono P σ Ω Cc Bc C B mc m hCc.le hBc.le
      (by dsimp [C]; linarith) (by dsimp [B]; linarith) (le_max_left _ _) hc
  · exact actual_recursive_remainder_spec_mono P σ Cr Br C B mr m hCr.le hBr.le
      (by dsimp [C]; linarith) (by dsimp [B]; linarith) (le_max_right _ _) hr

#print axioms natural_order_scale_bound_mono
#print axioms actual_recursive_coefficient_spec_mono
#print axioms actual_recursive_remainder_spec_mono
#print axioms actual_recursive_gevrey_one
end WP.HigherOrder.V5
