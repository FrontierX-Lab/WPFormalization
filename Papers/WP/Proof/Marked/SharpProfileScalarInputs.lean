import Papers.WP.Proof.HigherOrder.V5ActualMarkedScalarInputs
import Papers.WP.Proof.HigherOrder.V5SeparatingActualInputs

/-! Common geometric constants for the actual scalar prefixes and remainders. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries Finset

theorem sharp_actual_scalar_inputs (P : PsiTheory) :
    ∃ C b M₀ : ℝ, 1 ≤ C ∧ 1 ≤ b ∧ 0 ≤ M₀ ∧
      ∀ M ≥ M₀, ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ Y ∈ Icc (0:ℝ) y₀,
        (∀ i : ℕ, |PowerSeries.coeff i (formalCusp P Y p)|+
          |PowerSeries.coeff i (formalGenus P Y p)| ≤ C*b^i*((p:ℝ)+M*i)^i) ∧
        (∀ i : ℕ, 1 ≤ i →
          |cuspCorrection P g p Y-truncationValue (formalCusp P Y p) i (1/(complexity g p:ℝ))|+
          |genusCorrection P g p Y-truncationValue (formalGenus P Y p) i (1/(complexity g p:ℝ))| ≤
            C*b^i*((p:ℝ)+M*i)^i/(complexity g p:ℝ)^i) := by
  obtain ⟨_,_,hρ,_,_,_,_⟩ := selected_actual_kernel_geometric_bounds
  have hlog : 0 < Real.log mergerKernelRadius := Real.log_pos hρ
  obtain ⟨Cc,bc,Mc,hCc,hbc,hMc,_,hCoeff⟩ :=
    selected_actual_coefficients_ge_one P (Real.log mergerKernelRadius/2) (by linarith) (by linarith)
  obtain ⟨Cr,br,Mr,hCr,hbr,hMr,hRem⟩ := actual_all_scalar_remainders_single_weight P
  let C := max Cc Cr
  let b := max bc br
  let M₀ := max Mc Mr
  refine ⟨C,b,M₀,hCc.trans (le_max_left _ _),hbc.trans (le_max_left _ _),
    hMc.le.trans (le_max_left _ _),?_⟩
  intro M hM g p hp hStable Y hY
  have hm₁ : Mc ≤ M := (le_max_left _ _).trans hM
  have hm₂ : Mr ≤ M := (le_max_right _ _).trans hM
  have hb₀ : 0 ≤ b := hbr.le.trans (le_max_right _ _)
  have hC₀ : 0 ≤ C := hCr.le.trans (le_max_right _ _)
  have hmajor (C' b' M' : ℝ) (hc : C' ≤ C) (hb' : b' ≤ b) (hb'₀ : 0 ≤ b')
      (hm : M' ≤ M) (hm₀ : 0 ≤ M') (i : ℕ) :
      C'*b'^i*((p:ℝ)+M'*i)^i ≤ C*b^i*((p:ℝ)+M*i)^i := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul hc (pow_le_pow_left₀ hb'₀ hb' i) (by positivity) hC₀
    · exact pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))) i
  constructor
  · intro i
    have ht := (hCoeff i p hp Y hY).trans
      (hmajor Cc bc Mc (le_max_left _ _) (le_max_left _ _) (zero_le_one.trans hbc) hm₁ hMc.le i)
    simpa only [formalCusp,formalGenus,PowerSeries.coeff_mk] using ht
  · intro i hi
    have ht := (hRem g p hp hStable i hi Y hY).trans
      (div_le_div_of_nonneg_right
        (hmajor Cr br Mr (le_max_right _ _) (le_max_right _ _) hbr.le hm₂ hMr i) (by positivity))
    simpa only [truncationValue_at_inverse,formalCusp,formalGenus,PowerSeries.coeff_mk] using ht

end WP.HigherOrder.V5
