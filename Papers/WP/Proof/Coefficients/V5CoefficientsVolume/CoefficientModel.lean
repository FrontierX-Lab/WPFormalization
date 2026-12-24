import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Dictionary
import Papers.WP.Proof.Coefficients.OneBoundaryModelComparison
import Papers.WP.Proof.Coefficients.OneBoundaryBracketModel
import Papers.WP.Proof.Volumes.OriginNormalization

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter Asymptotics WP.External WP.Task2.CoefficientsWindows WP.Coefficients
open scoped _root_.Topology

theorem coefficient_model_subexponential_proof (P : PsiTheory) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        Real.exp (-C*(Real.log ((g : ℝ)+1))^2) ≤
          bracketB P g k/oneBoundaryBracketModel g k ∧
        bracketB P g k/oneBoundaryBracketModel g k ≤ Real.exp (C*Real.sqrt g) := by
  obtain ⟨C,hC,hb⟩ := harmonic_comparison P 1 (by norm_num)
  refine ⟨4*C,by positivity,1,?_⟩
  intro g _ hg k hk
  have hgr : (1:ℝ)≤g := by exact_mod_cast hg
  have hs : Stable g 1 := by unfold Stable;omega
  have hd : [k].sum≤dimension g 1 := by simp only [List.sum_singleton,dimension];omega
  have H := hb g [k] rfl hs hd 0 ⟨le_rfl,y₀_pos.le⟩
  rw [←bracketB_div_oneBoundaryBracketModel P g k hg hk] at H
  have heN : complexity g 1+1=2*g := by unfold complexity;omega
  have heR : (complexity g 1:ℝ)+1=2*(g:ℝ) := by exact_mod_cast heN
  have hl : Real.log ((complexity g 1:ℝ)+1)≤2*Real.log ((g:ℝ)+1) := by
    rw [heR]
    calc
      _≤Real.log (((g:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((g:ℝ)-1)])
      _=2*Real.log ((g:ℝ)+1) := by rw [Real.log_pow];norm_num
  have hln : 0≤Real.log ((complexity g 1:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (complexity g 1)])
  have hsqrt : Real.sqrt (complexity g 1:ℝ)≤2*Real.sqrt (g:ℝ) := by
    have hsq₁ := Real.sq_sqrt (show (0:ℝ)≤(complexity g 1:ℝ) from Nat.cast_nonneg _)
    have hsq₂ := Real.sq_sqrt (show (0:ℝ)≤(g:ℝ) from Nat.cast_nonneg _)
    nlinarith [Real.sqrt_nonneg (g:ℝ),Real.sqrt_nonneg (complexity g 1:ℝ)]
  have hp : 0<bracketB P g k/oneBoundaryBracketModel g k :=
    div_pos (bracketB_pos_admissible P g k hg hk) (oneBoundaryBracketModel_pos g k hg)
  have hlo : -(4*C)*(Real.log ((g:ℝ)+1))^2≤Real.log (bracketB P g k/oneBoundaryBracketModel g k) := by
    have hh : (Real.log ((complexity g 1:ℝ)+1))^2≤4*(Real.log ((g:ℝ)+1))^2 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh hC.le]
  have hup : Real.log (bracketB P g k/oneBoundaryBracketModel g k)≤(4*C)*Real.sqrt (g:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hC.le,Real.sqrt_nonneg (g:ℝ)]
  constructor
  · simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hlo
  · simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hup

theorem coefficient_model_logarithmic_proof (P : PsiTheory) :
    ∀ ε : ℝ, 0<ε → ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        |Real.log (bracketB P g k/oneBoundaryBracketModel g k)|/(g : ℝ) ≤ ε := by
  obtain ⟨C,hC,hb⟩ := oneBoundaryModelJ_log_comparison P
  have ht : Tendsto (fun g : ℕ => C/Real.sqrt (g:ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
  intro ε hε
  obtain ⟨G,hG⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨G,?_⟩
  intro g hg hg1 k hk
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hs : 0<Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr hgR
  have he : bracketB P g k/oneBoundaryBracketModel g k=mixedJ P g k/oneBoundaryModelJ g k := by
    rw [bracketB_div_oneBoundaryBracketModel P g k hg1 hk,mixedJ_div_oneBoundaryModelJ P g k hg1 hk]
  rw [he]
  calc
    _≤C*Real.sqrt (g:ℝ)/(g:ℝ) := div_le_div_of_nonneg_right (hb g hg1 k hk) hgR.le
    _=C/Real.sqrt (g:ℝ) := by
      field_simp
      rw [Real.sq_sqrt hgR.le]
    _≤ε := (hG g hg).le

theorem coefficient_parent_volume_scale_proof (P : PsiTheory) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      c*coefficientParentScale g ≤ volumeModel P g 1 ∧
      volumeModel P g 1 ≤ C*coefficientParentScale g := by
  obtain ⟨c,hc,hall⟩ := External.fixed_cusps_universal_leading P
  obtain ⟨C,hC,G₀,hbound⟩ := hall 1
  have ht : Tendsto (fun g : ℕ => C/(g:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using inverse_genus_tendsto_zero.const_mul C
  obtain ⟨G₁,hG₁⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0:ℝ)<c/2 by positivity)))
  refine ⟨(c/2)/Real.sqrt Real.pi,(c+C)/Real.sqrt Real.pi,by positivity,by positivity,max G₀ G₁,?_⟩
  intro g hg hg1
  have hgr : (1:ℝ)≤g := by exact_mod_cast hg1
  have hscale : fixedCuspLeadingScale g 1=coefficientParentScale g/Real.sqrt Real.pi := by
    rw [fixedCuspLeadingScale_one_gamma g hg1]
    unfold coefficientParentScale
    rw [Real.sqrt_mul Real.pi_pos.le]
    ring
  have hp : 0<fixedCuspLeadingScale g 1 := by
    rw [fixedCuspLeadingScale_one_gamma g hg1]
    have hh : 0<2*(g:ℝ)-1 := by linarith
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hh) (by positivity)) (by positivity)
  have hh : |volumeModel P g 1/fixedCuspLeadingScale g 1-c|≤C/g := hbound g ((le_max_left _ _).trans hg)
  have hl : c/2≤volumeModel P g 1/fixedCuspLeadingScale g 1 := by
    have := (abs_le.mp hh).1
    have := hG₁ g ((le_max_right _ _).trans hg)
    linarith
  have hu : volumeModel P g 1/fixedCuspLeadingScale g 1≤c+C := by
    have := (abs_le.mp hh).2
    have := div_le_self hC.le hgr
    linarith
  have hl' := (le_div_iff₀ hp).mp hl
  have hu' := (div_le_iff₀ hp).mp hu
  rw [hscale] at hl' hu'
  constructor
  · convert hl' using 1
    ring
  · convert hu' using 1
    ring

theorem exact_degree_codimension_proof (g k : ℕ) (hg : 1≤g) (hk : k≤3*g-2) :
    ((3*g-2-k : ℕ) : ℝ)/(2*(g : ℝ)-1) =
      (3-(2*(k : ℝ)+1)/(2*(g : ℝ)-1))/2 := by
  have hgr : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hn : 3*g-2-k+k+2=3*g := by omega
  have hnr : ((3*g-2-k:ℕ):ℝ)+(k:ℝ)+2=3*(g:ℝ) := by exact_mod_cast hn
  have hh : 2*(g:ℝ)-1≠0 := by
    have : (1:ℝ)≤g := by exact_mod_cast hg
    linarith
  field_simp
  nlinarith

theorem exact_profile_derivative_proof (α : ℝ) (hα : α∈Ioo 0 3) :
    HasDerivAt logDegreeProfile
      (Real.log (saddleZeta ((3-α)/2)/(2*α*(3-α)))) α := by
  have hu : (3-α)/2∈Icc (0:ℝ) (3/2) := by constructor <;>linarith [hα.1,hα.2]
  have hz : 0<saddleZeta ((3-α)/2) := saddleZeta_pos _ (by linarith [hα.2]) hu.2
  have he := saddleChi_mul_saddleZeta ((3-α)/2) hu
  have hq : adjacentProfileQ α=2*α*(3-α)/saddleZeta ((3-α)/2) := by
    unfold adjacentProfileQ
    field_simp
    nlinarith only [congrArg (fun x:ℝ => 4*α*x) he]
  have ht := logDegreeProfile_hasDerivAt α hα
  rw [hq,←Real.log_inv,inv_div] at ht
  exact ht

end WP.V5.CoefficientsVolume
