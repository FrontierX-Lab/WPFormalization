import Papers.WP.Proof.Analysis.V5ActualExtractionOriginRealAnalytic
import Papers.WP.Proof.HigherOrder.V5StrongOriginSource
import Papers.WP.Proof.HigherOrder.PhaseFamilyModel

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter PowerSeries
open scoped Topology

lemma actual_origin_finite_model_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (S : ℂ → ℂ) (A : ℕ → ℂ → ℂ) (r C B : ℝ),
      0 < r ∧ r < xCritical ∧ 0 < C ∧ 0 < B ∧
      AnalyticOnNhd ℂ S (Metric.closedBall 0 r) ∧ S 0 = 0 ∧ deriv S 0 = 2 ∧
      (∀ j, AnalyticOnNhd ℂ (A j) (Metric.closedBall 0 r)) ∧
      (∀ j z, ‖z‖ ≤ r → ‖A j z‖ ≤ C*B^j*(j.factorial:ℝ)) ∧
      A 0 0 = 1 ∧ A 1 0 = (markedCoefficient P p 1 0:ℂ) ∧
      ((fun x : ℝ => S (x:ℂ)) =ᶠ[𝓝 0] (fun x => (extractionS x:ℂ))) ∧
      ((fun x : ℝ => A 0 (x:ℂ)) =ᶠ[𝓝 0] (fun x => (extractionB p x:ℂ))) ∧
      ∀ g K : ℕ,
        AnalyticOnNhd ℂ (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*
          phaseFamilyModel S A (complexity g p) K z) (Metric.closedBall 0 r) ∧
        ((fun u : ℝ => (markedModel g p 0/Real.pi:ℂ)*phaseFamilyModel S A (complexity g p) K u)
          =ᶠ[𝓝 0] (fun u => (finiteMarkedModelValue P g p K u:ℂ))) := by
  obtain ⟨C0,B,hC0,hB,Ω,a,L,hΩ,hcover,hLa,hLr,hLb⟩ := markedCoefficient_common_complex_gevrey_one P p hp
  have hLb' : ∀ j z, z ∈ Ω → ‖L j z‖ ≤ C0*B^j*(j.factorial:ℝ) := by
    intro j z hz
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hLb j z hz)
  obtain ⟨S,Bc,ρ,D,Cs,hρ,hρx,hD,hCs,hSa,hS0,hSd,hBc0,htrace,hlocal,hAa,hAb,hcircle⟩ :=
    strong_origin_source_gevrey_one P p Ω L C0 B hΩ hcover hC0 hB
      (fun j => (hLa j).2) (fun j Y hY => (hLr j Y hY).2) hLb'
  let A := fun j => originMarkedAmplitude P p j Bc L
  let r := ρ/2
  have hr : 0 < r := by dsimp [r];positivity
  have hrρ : r < ρ := by dsimp [r];linarith
  have hAr : ∀ j, AnalyticOnNhd ℂ (A j) (Metric.closedBall 0 r) := by
    intro j
    apply (hAa j).mono
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    simpa only [Metric.mem_ball,dist_zero_right] using hn.trans_lt hrρ
  have hSr : AnalyticOnNhd ℂ S (Metric.closedBall 0 r) := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hlocal z (hn.trans hrρ.le)).1
  have hAmp : ∀ j : ℕ, ∀ x ∈ Ico (0:ℝ) ρ,
      A j (x:ℂ) = (extractionB p x*markedCoefficient P p j (inverseY x):ℂ) := by
    intro j x hx
    have hxc : x ∈ Ico (0:ℝ) xCritical := ⟨hx.1,hx.2.trans hρx⟩
    have hY := (inverseY_branch x hxc).1
    dsimp [A,originMarkedAmplitude]
    rw [(htrace x ⟨hx.1,hx.2.le⟩).2.2,PositiveConvolution.planarInverse_ofReal P x hxc,
      (hLr j (inverseY x) ⟨hY.1,hY.2.le⟩).2,←Complex.ofReal_mul]
  have hB0 : extractionB p 0 = 1 := by
    have ht := (htrace 0 ⟨le_rfl,hρ.le⟩).2.2
    simp only [Complex.ofReal_zero,hBc0] at ht
    exact_mod_cast ht.symm
  have hAmp0 : A 0 0 = 1 := by
    have ht := hAmp 0 0 ⟨le_rfl,hρ⟩
    simpa only [Complex.ofReal_zero,markedCoefficient_zero,mul_one,hB0,Complex.ofReal_one] using ht
  have hAmp1 : A 1 0 = (markedCoefficient P p 1 0:ℂ) := by
    have ht := hAmp 1 0 ⟨le_rfl,hρ⟩
    simpa only [Complex.ofReal_zero,WP.Analysis.inverseY_zero_value,hB0,Complex.ofReal_one,one_mul] using ht
  have hStrace := WP.Analysis.V5.actual_origin_phase_two_sided_trace P S hSa (by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with x hx hx0
    exact (htrace x ⟨hx0,by
      have hn : |x| < ρ := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
      exact (le_abs_self x).trans hn.le⟩).1)
  have hA0trace : (fun x : ℝ => A 0 (x:ℂ)) =ᶠ[𝓝 0] (fun x => (extractionB p x:ℂ)) := by
    apply WP.Analysis.V5.analytic_extension_two_sided_trace (extractionB p) (A 0) 0 ρ hρ
      (WP.Analysis.V5.actual_extraction_origin_real_analytic P p).2
      (by simpa only [Complex.ofReal_zero] using hAr 0 0 (by simp [hr.le]))
    intro x hx
    simpa only [markedCoefficient_zero,Complex.ofReal_one,mul_one] using hAmp 0 x hx
  refine ⟨S,A,r,D,B,hr,hrρ.trans hρx,hD,hB,hSr,hS0,hSd,hAr,?_,hAmp0,hAmp1,hStrace,hA0trace,?_⟩
  · intro j z hz
    exact hAb j z (hz.trans hrρ.le)
  · intro g K
    have hFa : AnalyticOnNhd ℂ (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*
        phaseFamilyModel S A (complexity g p) K z) (Metric.closedBall 0 r) := by
      intro z hz
      unfold phaseFamilyModel
      apply AnalyticAt.mul analyticAt_const
      apply AnalyticAt.mul
      · exact (analyticAt_const.mul (hSr z hz)).cexp
      · apply Finset.analyticAt_fun_sum
        intro j hj
        exact analyticAt_const.mul (hAr j z hz)
    refine ⟨hFa,?_⟩
    apply WP.Analysis.V5.analytic_extension_two_sided_trace (finiteMarkedModelValue P g p K)
      (fun z : ℂ => (markedModel g p 0/Real.pi:ℂ)*phaseFamilyModel S A (complexity g p) K z) 0 r hr
      (finite_marked_real_model_analytic P g p K hp 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩)
      (by simpa only [Complex.ofReal_zero] using hFa 0 (by simp [hr.le]))
    intro x hx
    have hxρ : x ∈ Ico (0:ℝ) ρ := ⟨hx.1,hx.2.trans hrρ⟩
    have hxc : x ∈ Ico (0:ℝ) xCritical := ⟨hx.1,hxρ.2.trans hρx⟩
    have hY := inverseY_branch x hxc
    have hmodel := WP.Analysis.extraction_factorization_proof g p (inverseY x) hY.1
    rw [hY.2] at hmodel
    have hsum : (∑ j ∈ Finset.range (K+1), (complexity g p:ℂ)⁻¹^j*A j (x:ℂ)) =
        (extractionB p x*realFiniteMarkedFactor P p (complexity g p) K (inverseY x):ℂ) := by
      simp only [realFiniteMarkedFactor,Complex.ofReal_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hAmp j x hxρ]
      simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,inv_pow]
      ring
    unfold phaseFamilyModel
    simp only [Complex.ofReal_natCast]
    rw [hsum,(htrace x ⟨hx.1,hxρ.2.le⟩).1,←Complex.ofReal_natCast,←Complex.ofReal_mul,
      ←Complex.ofReal_exp,←Complex.ofReal_mul,←Complex.ofReal_mul]
    unfold finiteMarkedModelValue
    rw [hmodel]
    push_cast
    ring

end WP.HigherOrder.V5
