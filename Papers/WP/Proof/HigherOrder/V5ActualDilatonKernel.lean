import Papers.WP.Proof.HigherOrder.V5ScalarLossOneCompound
import Papers.WP.Proof.HigherOrder.CuspRemainderStep

/-! The actual signed dilaton coefficients and inverse A use the same
selected ordinary complex kernel as all three coordinate rows. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma selected_actual_dilaton_geometric_bounds :
    ∃ K A₀ : ℝ, 1 < mergerKernelRadius ∧ 0 < K ∧ 0 < A₀ ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, ∀ l : ℕ, |bCoeff Y l| ≤ K / mergerKernelRadius ^ l) ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, |(WP.A Y)⁻¹| ≤ A₀) := by
  obtain ⟨K, A₀, hΩ, _hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, _hR', _hA, hAb, _hcoef, hbound, _hcrit, _hmom, _hsmallA, _hsmallB, _hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  refine ⟨K, A₀, hρ, hK, hA₀, ?_, ?_⟩
  · intro Y hY l
    have hphys := ComplexCanonical.actual_kernel_inputs_restrict_closed
      mergerKernelDomain hΩ hcover mergerKernelRoot hR hR0 hraw
      (fun z hz => (hunit z hz).1) Y hY
    have hb := (hbound (Y : ℂ) (hcover Y hY) l).2.2
    change ‖ComplexCanonical.bCoeff mergerKernelRoot (Y : ℂ) l‖ ≤ K / mergerKernelRadius ^ l at hb
    rw [hphys.2.2.1 l, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb
  · intro Y hY
    have hphys := ComplexCanonical.actual_kernel_inputs_restrict_closed
      mergerKernelDomain hΩ hcover mergerKernelRoot hR hR0 hraw
      (fun z hz => (hunit z hz).1) Y hY
    have hb := (hAb (Y : ℂ) (hcover Y hY)).2.2
    change ‖(ComplexCanonical.kernelA mergerKernelRoot (Y : ℂ))⁻¹‖ ≤ A₀ at hb
    rw [hphys.1, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb

#print axioms selected_actual_dilaton_geometric_bounds
end WP.HigherOrder.V5
