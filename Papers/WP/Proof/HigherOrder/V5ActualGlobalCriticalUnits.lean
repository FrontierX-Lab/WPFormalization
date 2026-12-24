import Papers.WP.Proof.HigherOrder.V5GaussianChartGluing
import Papers.WP.Proof.Volumes.CriticalVariance

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- Global divided differences of the actual stationary root and X produce
the critical units. The physical identities hold on the full interior, rather
than only as endpoint germs. These are ordinary kernel objects. -/
lemma actual_global_critical_kernel_units :
    ∃ D : Set ℂ, IsOpen D ∧ Convex ℝ D ∧
      (∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D) ∧
      ∃ k : CriticalKernelUnits,
        AnalyticOnNhd ℂ k.A D ∧ AnalyticOnNhd ℂ k.a₁ D ∧
        AnalyticOnNhd ℂ k.r₁ D ∧
        (∀ δ ∈ Ioo (0:ℝ) y₀,
          k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
          (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
          (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ)) ∧
        ∀ δ ∈ Ioo (0:ℝ) y₀,
          0 < (k.A (δ:ℂ)).re ∧ 0 < (k.a₁ (δ:ℂ)).re ∧
          0 < (k.r₁ (δ:ℂ)).re := by
  obtain ⟨Ω,hΩ,_hΩconv,hcover,R,Q,Ahat,hR,_hQ,hA,hmatch,_hmom,_hcoeff,_hunit,
    hraw,hR0,hR'⟩ := common_holomorphic_kernel_moments
  have hcrit : (y₀:ℂ) ∈ Ω := hcover y₀ ⟨y₀_pos.le,le_rfl⟩
  let Aδ : ℂ → ℂ := fun δ => Ahat ((y₀:ℂ)-δ)
  let a₁ : ℂ → ℂ := fun δ => -complexAUnit ((y₀:ℂ)-δ)
  let r₁ : ℂ → ℂ := fun δ => -dslope R (y₀:ℂ) ((y₀:ℂ)-δ)
  let E : Set ℂ := {δ | (y₀:ℂ)-δ ∈ Ω}
  have hE : IsOpen E := hΩ.preimage (continuous_const.sub continuous_id)
  have hcoverE : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ E := by
    intro δ hδ
    change (y₀:ℂ)-(δ:ℂ) ∈ Ω
    rw [←Complex.ofReal_sub]
    exact hcover (y₀-δ) ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
  have hAa : AnalyticOnNhd ℂ Aδ E := by
    intro δ hδ
    exact (hA _ hδ).comp (analyticAt_const.sub analyticAt_id)
  have haa : AnalyticOnNhd ℂ a₁ E := by
    intro δ _hδ
    exact ((complexAUnit_analytic _ (mem_univ _)).comp
      (analyticAt_const.sub analyticAt_id)).neg
  have hra : AnalyticOnNhd ℂ r₁ E := by
    intro δ hδ
    exact ((dslope_analyticOnNhd_complex Ω hΩ R hR y₀ hcrit _ hδ).comp
      (analyticAt_const.sub analyticAt_id)).neg
  have h0E : (0:ℂ) ∈ E := by simpa only [E,mem_ofPred_eq,sub_zero] using hcrit
  have hA0 : Aδ 0=(2/15:ℂ) := by
    dsimp only [Aδ]
    rw [sub_zero,(hmatch y₀ ⟨y₀_pos.le,le_rfl⟩).2]
    norm_num [WP.A,barH]
  have ha0 : a₁ 0=(criticalB:ℂ) := by
    have hsecond : deriv (deriv X) (y₀:ℂ)=-(criticalB:ℂ) := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using X_second_critical_value
    simp only [a₁,sub_zero,complexAUnit,dslope_same,hsecond,neg_neg]
  have hr0 : r₁ 0=3 := by simp only [r₁,sub_zero,dslope_same,hR'];norm_num
  have hphys (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) :
      Aδ (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*r₁ (δ:ℂ) := by
    have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
    refine ⟨?_,?_,?_⟩
    · dsimp only [Aδ]
      rw [←Complex.ofReal_sub,(hmatch _ ⟨hY.1,hY.2.le⟩).2]
    · calc
        (WP.a (y₀-δ):ℂ) = deriv X ((y₀-δ:ℝ):ℂ) := (derivX_ofReal _).symm
        _ = (((y₀-δ:ℝ):ℂ)-(y₀:ℂ))*complexAUnit ((y₀-δ:ℝ):ℂ) :=
          (complexAUnit_factor _).symm
        _ = (δ:ℂ)*a₁ (δ:ℂ) := by dsimp only [a₁];push_cast;ring
    · have hf := sub_smul_dslope R (y₀:ℂ) ((y₀:ℂ)-(δ:ℂ))
      rw [smul_eq_mul,hR0,sub_zero] at hf
      calc
        (WP.r (y₀-δ):ℂ) = R ((y₀:ℂ)-(δ:ℂ)) := by rw [←Complex.ofReal_sub,hraw _ hY]
        _ = (((y₀:ℂ)-(δ:ℂ))-(y₀:ℂ))*dslope R (y₀:ℂ) ((y₀:ℂ)-(δ:ℂ)) := hf.symm
        _ = (δ:ℂ)*r₁ (δ:ℂ) := by dsimp only [r₁];ring
  let k : CriticalKernelUnits :=
    { A := Aδ
      a₁ := a₁
      r₁ := r₁
      A_analytic := hAa 0 h0E
      a_analytic := haa 0 h0E
      r_analytic := hra 0 h0E
      A_zero := hA0
      a_zero := ha0
      r_zero := hr0
      physical := by
        filter_upwards [eventually_lt_nhds y₀_pos] with δ hδlt hδ
        exact ⟨hδlt,hphys δ ⟨hδ,hδlt⟩⟩ }
  obtain ⟨D,hD,hconv,hcoverD,hDE⟩ := gaussian_convex_segment_neighborhood 0 y₀ E hE hcoverE
  refine ⟨D,hD,hconv,hcoverD,k,hAa.mono hDE,haa.mono hDE,hra.mono hDE,hphys,?_⟩
  intro δ hδ
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hp := hphys δ hδ
  have han : a₁ (δ:ℂ)=((WP.a (y₀-δ)/δ:ℝ):ℂ) := by
    have hn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
    rw [Complex.ofReal_div]
    apply (eq_div_iff hn).mpr
    simpa only [Complex.ofReal_div,mul_comm] using hp.2.1.symm
  have hrn : r₁ (δ:ℂ)=((WP.r (y₀-δ)/δ:ℝ):ℂ) := by
    have hn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
    rw [Complex.ofReal_div]
    apply (eq_div_iff hn).mpr
    simpa only [Complex.ofReal_div,mul_comm] using hp.2.2.symm
  change 0 < (Aδ (δ:ℂ)).re ∧ 0 < (a₁ (δ:ℂ)).re ∧ 0 < (r₁ (δ:ℂ)).re
  rw [hp.1,han,hrn]
  simp only [Complex.ofReal_re]
  exact ⟨marked_A_pos _ ⟨hY.1,hY.2.le⟩,div_pos (a_pos _ hY) hδ.1,div_pos (r_pos _ hY) hδ.1⟩

end WP.HigherOrder.V5
