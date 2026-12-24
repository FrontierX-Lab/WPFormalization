import Papers.WP.Proof.HigherOrder.V5ActualGlobalCriticalUnits

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma critical_units_full_psi_physical (k : CriticalKernelUnits)
    (hphys : ∀ δ ∈ Ioo (0:ℝ) y₀,
      k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ))
    (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) :
    k.psiUnit (δ:ℂ)=((Psi (XR (y₀-δ))*δ^2:ℝ):ℂ) := by
  obtain ⟨hA,ha,hr⟩ := hphys δ hδ
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  rw [CriticalKernelUnits.psiUnit,←Complex.ofReal_sub,X_eq_ofReal_XR,Psi_XR_eq_kernel_ratio _ hY]
  push_cast
  rw [ha,hr,←hA]
  have hn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  field_simp

/-- Analyticity at every physical point uses only the actual ordinary unit
identities and the ordinary kernel continuation. -/
lemma critical_units_psi_analytic_at_physical (k : CriticalKernelUnits)
    (D : Set ℂ) (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D)
    (hA : AnalyticOnNhd ℂ k.A D) (ha : AnalyticOnNhd ℂ k.a₁ D)
    (hr : AnalyticOnNhd ℂ k.r₁ D)
    (hphys : ∀ δ ∈ Ioo (0:ℝ) y₀,
      k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ))
    (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) : AnalyticAt ℂ k.psiUnit (δ:ℂ) := by
  have hδD := hD δ ⟨hδ.1.le,hδ.2.le⟩
  obtain ⟨hAv,hav,hrv⟩ := hphys δ hδ
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hAn : k.A (δ:ℂ) ≠ 0 := by
    rw [hAv]
    exact_mod_cast (marked_A_pos _ ⟨hY.1,hY.2.le⟩).ne'
  have han : k.a₁ (δ:ℂ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hav
    exact (by exact_mod_cast (a_pos _ hY).ne' : (WP.a (y₀-δ):ℂ) ≠ 0) hav
  have hrn : k.r₁ (δ:ℂ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hrv
    exact (by exact_mod_cast (r_pos _ hY).ne' : (WP.r (y₀-δ):ℂ) ≠ 0) hrv
  exact ((X_differentiable.analyticAt _).comp (analyticAt_const.sub analyticAt_id)).div
    (((hA _ hδD).mul (ha _ hδD)).mul (hr _ hδD))
    (mul_ne_zero (mul_ne_zero hAn han) hrn)

/-- The variance identity is proved by differentiating the full actual
physical trace, not by extending a merely endpoint identity formally. -/
lemma critical_units_full_variance_physical (k : CriticalKernelUnits)
    (hphys : ∀ δ ∈ Ioo (0:ℝ) y₀,
      k.A (δ:ℂ)=(WP.A (y₀-δ):ℂ) ∧
      (WP.a (y₀-δ):ℂ)=(δ:ℂ)*k.a₁ (δ:ℂ) ∧
      (WP.r (y₀-δ):ℂ)=(δ:ℂ)*k.r₁ (δ:ℂ))
    (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀)
    (hpan : AnalyticAt ℂ k.psiUnit (δ:ℂ)) :
    k.varianceUnit (δ:ℂ)=((euler Psi (XR (y₀-δ))*δ^4:ℝ):ℂ) := by
  obtain ⟨_hA,ha,_hr⟩ := hphys δ hδ
  let Y : ℝ := y₀-δ
  let x : ℝ := XR Y
  have hY : Y ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hx : x ∈ Ico (0:ℝ) xCritical := by
    refine ⟨XR_nonneg_interior Y hY,?_⟩
    exact XR_strictMonoOn hY.2.le (by simp) hY.2
  have heq : (fun ε : ℝ => k.psiUnit (ε:ℂ)) =ᶠ[𝓝 δ]
      (fun ε : ℝ => ((Psi (XR (y₀-ε))*ε^2:ℝ):ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with ε hε
    exact critical_units_full_psi_physical k hphys ε hε
  have hX : HasDerivAt (fun ε : ℝ => XR (y₀-ε)) (-a Y) δ := by
    have hs : HasDerivAt (fun ε : ℝ => y₀-ε) (-1) δ := by
      convert! (hasDerivAt_const δ y₀).sub (hasDerivAt_id δ) using 1; simp
    convert! (XR_hasDerivAt Y).comp δ hs using 1; simp only [mul_neg_one]
  have hΨ : HasDerivAt (fun ε : ℝ => Psi (XR (y₀-ε))) (-(a Y*deriv Psi x)) δ := by
    convert! (Psi_analyticAt_interior x hx).differentiableAt.hasDerivAt.comp δ hX using 1; ring
  have hd := (hΨ.mul ((hasDerivAt_id δ).pow 2)).ofReal_comp
  have hd' := (hpan.differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq heq.symm
  have hder : deriv k.psiUnit (δ:ℂ)=
      (((-(a Y*deriv Psi x))*δ^2+Psi x*(2*δ):ℝ):ℂ) := by
    have hed := hd'.unique hd
    simpa only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,x,Y] using hed
  have hv := heq.self_of_nhds
  change k.psiUnit (δ:ℂ)=_ at hv
  rw [CriticalKernelUnits.varianceUnit,←Complex.ofReal_sub,X_eq_ofReal_XR,hder,hv]
  change (x:ℂ)*(2*((Psi x*δ^2:ℝ):ℂ)-(δ:ℂ)*
    (((-(a Y*deriv Psi x))*δ^2+Psi x*(2*δ):ℝ):ℂ))/k.a₁ (δ:ℂ)=_
  have han : k.a₁ (δ:ℂ) ≠ 0 := by
    intro hz
    have haz : (a Y:ℂ)=0 := by simpa only [hz,mul_zero] using ha
    exact (by exact_mod_cast (a_pos Y hY).ne' : (a Y:ℂ) ≠ 0) haz
  simp only [WP.euler]
  push_cast
  rw [ha]
  field_simp
  ring

end WP.HigherOrder.V5
