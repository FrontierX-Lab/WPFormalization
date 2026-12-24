import Papers.WP.Proof.HigherOrder.V5NoncriticalKernelRestriction
import Papers.WP.Proof.Analysis.V5TwoSidedExtensionTrace
import Papers.WP.Proof.HigherOrder.V5ComplexCuspInverse
import Papers.WP.Proof.Analysis.RealAnalyticTrace

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter PowerSeries WP.Analysis
open scoped Topology

lemma canonical_inputs_two_sided_trace (P : PsiTheory) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (R : ℂ → ℂ) (hR : AnalyticOnNhd ℂ R Ω) (hR0 : R (y₀:ℂ) = 0)
    (hunit : ∀ z ∈ Ω, complexAUnit z ≠ 0)
    (hraw : ∀ Y ∈ Ico (0:ℝ) y₀, R (Y:ℂ) = (r Y:ℂ))
    (Y0 : ℝ) (hY0 : Y0 ∈ Ico (0:ℝ) y₀) (hY0Ω : (Y0:ℂ) ∈ Ω) :
    ∀ᶠ Y : ℝ in 𝓝 Y0,
      R (Y:ℂ) = (r Y:ℂ) ∧ ComplexCanonical.kernelA R (Y:ℂ) = (A Y:ℂ) ∧
      ∀ p : ℕ, ComplexCanonical.formalCusp P R (Y:ℂ) p =
        ComplexCanonical.ofRealSeries (WP.HigherOrder.formalCusp P Y p) := by
  have hr := WP.Analysis.V5.actual_first_root_extension_two_sided_trace R Y0 hY0 (hR _ hY0Ω) hraw
  have hΩreal : ∀ᶠ Y : ℝ in 𝓝 Y0, (Y:ℂ) ∈ Ω :=
    (Complex.continuous_ofReal.tendsto Y0).eventually (hΩ.mem_nhds hY0Ω)
  filter_upwards [hr,hΩreal,eventually_lt_nhds hY0.2] with Y hrY hYΩ hY
  have ha : a Y ≠ 0 := (a_pos_before_y₀ Y hY).ne'
  obtain ⟨hA,hw,hb,hs⟩ := actual_kernel_inputs_restrict_noncritical P R hR0 Y hY.ne ha (hunit _ hYΩ) hrY
  exact ⟨hrY,hA,(ComplexCanonical.formalSeries_ofReal P R Y hA hw hb hs).2.1⟩

lemma actual_transport_quotient_real_analytic (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (j : ℕ) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    AnalyticAt ℝ (fun v => WP.HigherOrder.transportCoefficient P p j v/(A v*r v)) Y := by
  obtain ⟨Ω,R,C,B,hΩ,hΩv,hcover,hC,hB,hR,hunit,hraw,hR0,hR',hA,hAne,hca,hInv⟩ :=
    common_complex_cusp_inverse_gevrey_one P p hp
  have hYΩ := hcover Y ⟨hY.1,hY.2.le⟩
  let G : ℂ → ℂ := fun z => ComplexCanonical.transportCoefficient P R p j z/
    (ComplexCanonical.kernelA R z*R z)
  have hRne : R (Y:ℂ) ≠ 0 := by
    rw [hraw Y hY]
    exact_mod_cast (r_pos Y hY).ne'
  have hGa : AnalyticAt ℂ G (Y:ℂ) :=
    (ComplexCanonical.transportCoefficient_analyticOnNhd Ω P R p j hca _ hYΩ).div
      ((hA _ hYΩ).mul (hR _ hYΩ)) (mul_ne_zero (hAne _ hYΩ) hRne)
  apply analyticAt_real_of_complex_trace G _ Y hGa
  filter_upwards [canonical_inputs_two_sided_trace P Ω hΩ R hR hR0 hunit hraw Y hY hYΩ] with v hv
  dsimp [G,ComplexCanonical.transportCoefficient]
  rw [hv.2.2 p,←ComplexCanonical.ofRealSeries_inv,ComplexCanonical.ofRealSeries_coeff,hv.2.1,hv.1]
  simp only [WP.HigherOrder.transportCoefficient,Complex.ofReal_div,Complex.ofReal_mul]

end WP.HigherOrder.V5
