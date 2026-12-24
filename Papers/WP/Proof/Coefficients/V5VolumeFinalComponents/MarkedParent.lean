import Papers.WP.Proof.Volumes.LeadingMarkedComparison
import Papers.WP.Proof.Volumes.RatioModelIdentities
import Papers.WP.Proof.Marked.VolumeRatios

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.FinalComponents
open Set Filter WP.Analysis
open scoped Topology

lemma actual_marked_prefactor_tendsto (P : PsiTheory) (p : ℕ) (hp : 1≤p)
    (gs : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (xs : ℕ→ℝ)
    (hx : ∀ᶠ j in atTop,xs j∈Ico (0:ℝ) xCritical) :
    Tendsto (fun j => Real.pi*markedF P (gs j) p (xs j)/markedModel (gs j) p (inverseY (xs j)))
      atTop (𝓝 1) := by
  obtain ⟨C,H,hC,hH,_,he⟩ := marked_leading_relative_error P p hp
  have hc := (complexity_real_tendsto_atTop p).comp hg
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa only [Function.comp_def] using hc.const_div_atTop C)
  filter_upwards [hc.eventually_ge_atTop H,hx] with j hj hxj
  simpa only [Real.norm_eq_abs,markedLeadingError] using he (gs j) hj (xs j) hxj

lemma cusp_count_tendsto (gs ns : ℕ→ℕ) (lam : ℝ) (hlam : 0<lam)
    (hg : Tendsto gs atTop atTop)
    (hn : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun j => (ns j:ℝ)) atTop atTop := by
  have hgR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hg
  have hlower : ∀ᶠ j in atTop,(lam/2)*(gs j:ℝ)≤(ns j:ℝ) := by
    filter_upwards [hn.eventually (lt_mem_nhds (by linarith : lam/2<lam)),hg.eventually_ge_atTop 1] with j hj hgj
    have hp : 0<(gs j:ℝ) := by exact_mod_cast (show 0<gs j by omega)
    have hh := (lt_div_iff₀ hp).mp hj
    linarith only [hh]
  exact tendsto_atTop_mono' atTop hlower (hgR.const_mul_atTop (by positivity : 0<lam/2))

lemma complexity_succ_ratio_tendsto (gs : ℕ→ℕ) (hg : Tendsto gs atTop atTop) :
    Tendsto (fun j => Real.sqrt ((complexity (gs j) 1:ℝ)/(complexity (gs j) 1+1:ℕ)))
      atTop (𝓝 1) := by
  have hc := (complexity_real_tendsto_atTop 1).comp hg
  have hc1 : Tendsto (fun j => (complexity (gs j) 1:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 hc
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hc1.const_div_atTop (1:ℝ))
  simp only [sub_zero] at hh
  have hr : Tendsto (fun j => (complexity (gs j) 1:ℝ)/(complexity (gs j) 1+1:ℕ)) atTop (𝓝 1) := by
    apply hh.congr'
    exact Eventually.of_forall (fun j => by push_cast;field_simp;ring)
  simpa only [Real.sqrt_one,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hr

lemma model_parent_saddle_identity (g n : ℕ) (hg : 2≤g) (x : ℝ) (hx : x∈Ioo (0:ℝ) xCritical)
    (hsaddle : (2*(g:ℝ)-1)*Psi x=(n:ℝ)-1) :
    (markedModel g 2 (inverseY x)/markedModel g 1 (inverseY x))/((n:ℝ)/x)=
      Real.sqrt ((complexity g 1:ℝ)/(complexity g 1+1:ℕ))*((n:ℝ)-1)/(n:ℝ) := by
  have hY := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hXY := (inverseY_branch x ⟨hx.1.le,hx.2⟩).2
  have hs : Stable g 1 := by unfold Stable;omega
  have hM : markedModel g 1 (inverseY x)≠0 := (markedModel_pos_parameter g 1 hs _ hY).ne'
  have hAp := marked_A_pos _ ⟨hY.1,hY.2.le⟩
  have hA := hAp.ne'
  have hap := a_pos _ hY
  have ha := hap.ne'
  have hrp := r_pos _ hY
  have hr := hrp.ne'
  have hc : (complexity g 1:ℝ)=2*(g:ℝ)-1 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpsi : Psi x=x/(A (inverseY x)*a (inverseY x)*r (inverseY x)) := by
    rw [←hXY,Psi_XR_eq_kernel_ratio _ hY,hXY]
  rw [hpsi,←hc] at hsaddle
  have hn : (n:ℝ)≠0 := by
    have hp : 0<Psi x := by
      rw [hpsi]
      exact div_pos hx.1 (mul_pos (mul_pos hAp hap) hrp)
    have hgp : 0<(complexity g 1:ℝ) := by
      rw [hc]
      have hh : (2:ℝ)≤g := by exact_mod_cast hg
      linarith
    have hh := mul_pos hgp hp
    rw [hpsi] at hh
    nlinarith only [hh,hsaddle]
  rw [show (2:ℕ)=1+1 from rfl,ratioModel_cusp_identity g 1 hs _ hY]
  have hsad := (div_eq_iff (mul_ne_zero (mul_ne_zero hA ha) hr)).mp
    (show (complexity g 1:ℝ)*x/(A (inverseY x)*a (inverseY x)*r (inverseY x))=(n:ℝ)-1 by simpa only [mul_div_assoc] using hsaddle)
  field_simp
  nlinarith only [congrArg (fun t:ℝ => t*Real.sqrt ((complexity g 1:ℝ)/(complexity g 1+1:ℕ))) hsad]

theorem positive_root_derivative_proof (P : PsiTheory) (gs ns : ℕ→ℕ)
    (xs : ℕ→ℝ) (lam : ℝ) (hlam : 0<lam)
    (hg : Tendsto gs atTop atTop)
    (hn : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop (𝓝 lam))
    (hx : ∀ᶠ j in atTop,xs j∈Ioo (0:ℝ) xCritical ∧
      (2*(gs j:ℝ)-1)*Psi (xs j)=(ns j:ℝ)-1) :
    Tendsto (fun j => ((iteratedDeriv 2 (Phi P (gs j)) (xs j)).re/
      (iteratedDeriv 1 (Phi P (gs j)) (xs j)).re)/((ns j:ℝ)/xs j)) atTop (𝓝 1) := by
  have hxco : ∀ᶠ j in atTop,xs j∈Ico (0:ℝ) xCritical := hx.mono (fun _ hj => ⟨hj.1.1.le,hj.1.2⟩)
  have h1 := actual_marked_prefactor_tendsto P 1 le_rfl gs hg xs hxco
  have h2 := actual_marked_prefactor_tendsto P 2 (by omega) gs hg xs hxco
  have hnR := cusp_count_tendsto gs ns lam hlam hg hn
  have hnratio : Tendsto (fun j => ((ns j:ℝ)-1)/(ns j:ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hnR.const_div_atTop (1:ℝ))
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hnR.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    field_simp
  have hh := ((h2.div h1 (by norm_num : (1:ℝ)≠0)).mul (complexity_succ_ratio_tendsto gs hg)).mul hnratio
  simp only [div_self (by norm_num : (1:ℝ)≠0),one_mul] at hh
  apply hh.congr'
  filter_upwards [hx,hg.eventually_ge_atTop 2] with j hj hgj
  have hs : Stable (gs j) 1 := by unfold Stable;omega
  have hs2 : Stable (gs j) 2 := by unfold Stable;omega
  have hF := (markedF_positive_cusp_weight P (gs j) 1 le_rfl hs (xs j) ⟨hj.1.1.le,hj.1.2⟩).ne'
  have hY := (inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).1
  have hM1 := (markedModel_pos_parameter (gs j) 1 hs _ hY).ne'
  have hM2 := (markedModel_pos_parameter (gs j) 2 hs2 _ hY).ne'
  have he := model_parent_saddle_identity (gs j) (ns j) hgj (xs j) hj.1 hj.2
  calc
    _ = (markedF P (gs j) 2 (xs j)/markedF P (gs j) 1 (xs j))/((ns j:ℝ)/xs j) := by
      simp only [Pi.div_apply]
      have he' : Real.sqrt ((complexity (gs j) 1:ℝ)/(complexity (gs j) 1+1:ℕ))*
          (((ns j:ℝ)-1)/(ns j:ℝ))=
          (markedModel (gs j) 2 (inverseY (xs j))/markedModel (gs j) 1 (inverseY (xs j)))/((ns j:ℝ)/xs j) := by
        simpa only [mul_div_assoc] using he.symm
      rw [mul_assoc,he']
      field_simp [Real.pi_ne_zero,hM1,hM2,hF]
    _ = _ := rfl

end WP.V5.CoefficientsVolume.FinalComponents
