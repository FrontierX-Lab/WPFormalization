import Papers.WP.Proof.HigherOrder.V5GlobalVariancePhysical
import Papers.WP.Proof.Analysis.RatioSaddleCurvature

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- A common branch neighborhood for the actual critical units, mean and
variance. Its positivity is a consequence of their full physical traces. -/
lemma global_units_positive_neighborhood (k : CriticalKernelUnits)
    (D : Set ℂ) (hD : IsOpen D) (hcoverD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D)
    (hA : AnalyticOnNhd ℂ k.A D) (ha : AnalyticOnNhd ℂ k.a₁ D)
    (hr : AnalyticOnNhd ℂ k.r₁ D)
    (hphys : ∀ δ ∈ Ioo (0:ℝ) y₀,
      k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ))
    (hpos : ∀ δ ∈ Ioo (0:ℝ) y₀,
      0 < (k.A (δ:ℂ)).re ∧ 0 < (k.a₁ (δ:ℂ)).re ∧ 0 < (k.r₁ (δ:ℂ)).re)
    (d : ℝ) (hd : d ∈ Ico (0:ℝ) y₀) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ δ ∈ Icc (0:ℝ) d, (δ:ℂ) ∈ V) ∧ V ⊆ D ∧
      AnalyticOnNhd ℂ k.psiUnit V ∧ AnalyticOnNhd ℂ k.varianceUnit V ∧
      ∀ z ∈ V, 0 < (k.A z).re ∧ 0 < (k.a₁ z).re ∧ 0 < (k.r₁ z).re ∧
        0 < (k.psiUnit z).re ∧ 0 < (k.varianceUnit z).re := by
  have hpoints (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) d) :
      AnalyticAt ℂ k.psiUnit (δ:ℂ) ∧ AnalyticAt ℂ k.varianceUnit (δ:ℂ) ∧
      0 < (k.A (δ:ℂ)).re ∧ 0 < (k.a₁ (δ:ℂ)).re ∧ 0 < (k.r₁ (δ:ℂ)).re ∧
      0 < (k.psiUnit (δ:ℂ)).re ∧ 0 < (k.varianceUnit (δ:ℂ)).re := by
    by_cases he : δ=0
    · subst δ
      refine ⟨by simpa only [Complex.ofReal_zero] using k.psiUnit_analytic,
        by simpa only [Complex.ofReal_zero] using k.varianceUnit_analytic,?_,?_,?_,?_,?_⟩
      · rw [Complex.ofReal_zero,k.A_zero];norm_num
      · rw [Complex.ofReal_zero,k.a_zero,Complex.ofReal_re];exact criticalB_pos
      · rw [Complex.ofReal_zero,k.r_zero];norm_num
      · rw [Complex.ofReal_zero,k.psiUnit_zero,Complex.ofReal_re]
        exact mul_pos (by norm_num) y₀_pos
      · rw [Complex.ofReal_zero,k.varianceUnit_zero,Complex.ofReal_re]
        exact mul_pos (by norm_num) (sq_pos_of_pos y₀_pos)
    have hδp : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm he)
    have hδi : δ ∈ Ioo (0:ℝ) y₀ := ⟨hδp,hδ.2.trans_lt hd.2⟩
    have hp := critical_units_psi_analytic_at_physical k D hcoverD hA ha hr hphys δ hδi
    have hv : AnalyticAt ℂ k.varianceUnit (δ:ℂ) := by
      apply (((X_differentiable.analyticAt _).comp (analyticAt_const.sub analyticAt_id)).mul
        ((analyticAt_const.mul hp).sub (analyticAt_id.mul hp.deriv))).div
        (ha _ (hcoverD δ ⟨hδp.le,hδi.2.le⟩))
      exact ne_of_apply_ne Complex.re (ne_of_gt (hpos δ hδi).2.1)
    have hY : y₀-δ ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hδi.2,sub_lt_self _ hδp⟩
    refine ⟨hp,hv,(hpos δ hδi).1,(hpos δ hδi).2.1,(hpos δ hδi).2.2,?_,?_⟩
    · rw [critical_units_full_psi_physical k hphys δ hδi,Complex.ofReal_re]
      exact mul_pos (ratioSaddle_mean_pos _ hY) (sq_pos_of_pos hδp)
    · rw [critical_units_full_variance_physical k hphys δ hδi hp,Complex.ofReal_re]
      exact mul_pos (ratioSaddle_variance_pos _ hY) (pow_pos hδp 4)
  let P : ℂ → Prop := fun z => z ∈ D ∧ AnalyticAt ℂ k.psiUnit z ∧
    AnalyticAt ℂ k.varianceUnit z ∧ 0 < (k.A z).re ∧ 0 < (k.a₁ z).re ∧
    0 < (k.r₁ z).re ∧ 0 < (k.psiUnit z).re ∧ 0 < (k.varianceUnit z).re
  let O : Set ℂ := interior {z | P z}
  have hO : IsOpen O := isOpen_interior
  have hcoverO (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) d) : (δ:ℂ) ∈ O := by
    obtain ⟨hp,hv,hAp,hap,hrp,hpp,hvp⟩ := hpoints δ hδ
    have hδD := hcoverD δ ⟨hδ.1,hδ.2.trans hd.2.le⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hApos : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (k.A z).re :=
      (Complex.continuous_re.continuousAt.comp (hA _ hδD).continuousAt).tendsto.eventually (eventually_gt_nhds hAp)
    have hapos : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (k.a₁ z).re :=
      (Complex.continuous_re.continuousAt.comp (ha _ hδD).continuousAt).tendsto.eventually (eventually_gt_nhds hap)
    have hrpos : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (k.r₁ z).re :=
      (Complex.continuous_re.continuousAt.comp (hr _ hδD).continuousAt).tendsto.eventually (eventually_gt_nhds hrp)
    have hppos : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (k.psiUnit z).re :=
      (Complex.continuous_re.continuousAt.comp hp.continuousAt).tendsto.eventually (eventually_gt_nhds hpp)
    have hvpos : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (k.varianceUnit z).re :=
      (Complex.continuous_re.continuousAt.comp hv.continuousAt).tendsto.eventually (eventually_gt_nhds hvp)
    filter_upwards [hD.mem_nhds hδD,hp.eventually_analyticAt,hv.eventually_analyticAt,
      hApos,hapos,hrpos,hppos,hvpos] with z hz hpa hva h1 h2 h3 h4 h5
    exact ⟨hz,hpa,hva,h1,h2,h3,h4,h5⟩
  obtain ⟨V,hV,hconv,hcoverV,hVO⟩ := gaussian_convex_segment_neighborhood 0 d O hO hcoverO
  have hVP (z : ℂ) (hz : z ∈ V) : P z :=
    (interior_subset : interior {z | P z} ⊆ {z | P z}) (hVO hz)
  exact ⟨V,hV,hconv,hcoverV,(fun z hz => (hVP z hz).1),
    (fun z hz => (hVP z hz).2.1),(fun z hz => (hVP z hz).2.2.1),
    (fun z hz => (hVP z hz).2.2.2)⟩

end WP.HigherOrder.V5
