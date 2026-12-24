import Papers.WP.Proof.Volumes.FixedCuspDegree
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ShiftedCuspPolynomialAlgebra
import Papers.WP.Proof.HigherOrder.V5ActualMarkedScalarInputs
import Papers.WP.Proof.HigherOrder.V5ActualUnmarkedProfileInput
import Papers.WP.Proof.HigherOrder.V5UnmarkedCuspGevreyOne
import Papers.WP.Proof.Volumes.FixedCuspBase

/-! Transport of the normalized volumes to a common scale of twice the genus. -/

noncomputable section
namespace WP.HigherOrder
open WP.Analysis PowerSeries Filter
open WP.V5.Spectral.LeadingPantsVolumeProof

private theorem fixed_cusp_marked_correction (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    GevreyOneSequence (fun g => (complexity g p : ℝ))
      (fun g => cuspCorrection P g p 0) (formalCusp P 0 p) := by
  obtain ⟨C, B, M, hC, hB, hM, h⟩ := V5.actual_all_scalar_remainders_single_weight P
  let b := B * (((p : ℝ) + M) * Real.exp 1)
  have hb : 0 < b := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    dsimp [b]
    positivity
  refine ⟨C,b,1,2,hC,hb,one_pos,?_⟩
  intro g hg
  have hcomp : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  refine ⟨hcomp,?_⟩
  intro K _
  have hMain := h g p hp (by unfold Stable; omega) (K+1) (by omega)
    0 ⟨le_rfl,y₀_pos.le⟩
  simp only [inversePowerTruncation, formalCusp, PowerSeries.coeff_mk]
  apply (le_add_of_nonneg_right (abs_nonneg _)).trans (hMain.trans _)
  have hw := Analysis.V5.fixed_marking_order_factorial_bound p M (Nat.cast_nonneg _) hM
    (K+1) (by omega)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
    (by positivity)).trans_eq ?_
  simp only [b, mul_pow]
  ring

private theorem fixed_cusp_common_shift (p : ℕ) :
    (fun g => (complexity g p : ℝ) + (2 - (p : ℝ))) =ᶠ[atTop]
      (fun g : ℕ => 2 * (g : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
  dsimp only [complexity]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem doubleGenus_tendsto :
    Tendsto (fun g : ℕ => 2 * (g : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)

private theorem fixed_cusp_correction (P : PsiTheory) (p : ℕ) :
    GevreyTwoSequence (fun g : ℕ => 2 * (g : ℝ))
      (fun g => (cuspCorrection P g p 0)⁻¹) (fixedCuspStep P p) := by
  have hstep : GevreyOneSequence (fun g : ℕ => 2 * (g : ℝ))
      (fun g => cuspCorrection P g p 0) (complexityShift (2 - (p:ℝ)) (formalCusp P 0 p)) := by
    by_cases hzero : p = 0
    · subst p
      obtain ⟨σ,C,B,M,_,hσ,hC,hB,hM,hp⟩ := V5.actual_all_profile_remainders_small_weight P
      have h0 := V5.unmarked_cusp_shifted_gevrey_one_sequence_of_profile P σ C B M hσ hC hB hM hp
      have h1 := GevreyOneSequence.shift _ _ (complexity_real_tendsto_atTop 1) _ h0 (2-((1:ℕ):ℝ))
      have ht := GevreyOneSequence.congr_scale _ _ _ _ h1 (fixed_cusp_common_shift 1)
      rw [complexityShift_add_cusp] at ht
      norm_num at ht ⊢
      exact ht
    have hp := fixed_cusp_marked_correction P p (by omega)
    have h1 := GevreyOneSequence.shift _ _ (complexity_real_tendsto_atTop p) _ hp (2-(p:ℝ))
    exact GevreyOneSequence.congr_scale _ _ _ _ h1 (fixed_cusp_common_shift p)
  have hi := GevreyOneSequence.inv_unit _ _ doubleGenus_tendsto _ hstep (by simp)
  exact GevreyTwoSequence.of_gevreyOne _ _ doubleGenus_tendsto _ hi

private lemma fixed_cusp_ratio (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) :
    cuspCorrection P g n 0 = 4 * Real.pi^2 * (complexity g n : ℝ) *
      volumeModel P g n / volumeModel P g (n+1) := by
  rw [volumeModel_eq_W_at_zero, volumeModel_eq_W_at_zero, cuspCorrection, A_zero_parameter]
  have hd : dimension g (n + 1) = dimension g n + 1 := by unfold dimension; omega
  rw [hd, pow_succ]
  have hW : 0 < W P g (n + 1) 0 := W_pos P g (n + 1) (by omega)
    (by unfold Stable; omega) 0 ⟨le_rfl,y₀_pos.le⟩
  field_simp [hW.ne', Real.pi_ne_zero]
  ring

private lemma fixed_cusp_recurrence (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) :
    (cuspCorrection P g n 0)⁻¹ * (volumeModel P g n / fixedCuspLeadingScale g n) =
      volumeModel P g (n+1) / fixedCuspLeadingScale g (n+1) := by
  have hv : 0 < volumeModel P g n := by
    by_cases h : n = 0
    · subst n
      exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg
    rw [volumeModel_eq_W_at_zero]
    have hW := W_pos P g n (by omega) (by unfold Stable; omega) 0 ⟨le_rfl,y₀_pos.le⟩
    positivity
  have hs : fixedCuspLeadingScale g (n+1) =
      4 * Real.pi^2 * (complexity g n : ℝ) * fixedCuspLeadingScale g n := by
    have he : 2*g+(n+1)-3 = 2*g+n-3+1 := by omega
    have hk : complexity g n = 2*g+n-3+1 := by unfold complexity; omega
    rw [fixedCuspLeadingScale,fixedCuspLeadingScale,he,Nat.factorial_succ,
      Nat.cast_mul,pow_succ,hk]
    ring
  rw [fixed_cusp_ratio P g n hg, hs, inv_div]
  field_simp

theorem fixed_cusp_volume_gevrey (P : PsiTheory) (p : ℕ) :
    GevreyTwoSequence (fun g : ℕ => 2 * (g : ℝ))
      (fun g => volumeModel P g p / fixedCuspLeadingScale g p) (fixedCuspSeries P p) := by
  induction p with
  | zero =>
    have h := GevreyTwoSequence.shift _ _ (complexity_real_tendsto_atTop 1) _
      (unmarked_volume_gevrey_two_sequence P) (2-((1:ℕ):ℝ))
    have ht := GevreyTwoSequence.congr_scale _ _ _ _ h (fixed_cusp_common_shift 1)
    rw [show 2-((1:ℕ):ℝ)=1 by norm_num] at ht
    apply GevreyTwoSequence.congr _ _ _ _ ht
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    rw [leadingVolume_zero_eq_fixedCuspLeadingScale_proved g hg]
  | succ n ih =>
    have h := GevreyTwoSequence.mul _ _ _ doubleGenus_tendsto _ _
      (fixed_cusp_correction P n) ih
    apply GevreyTwoSequence.congr _ _ _ _ h
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    exact fixed_cusp_recurrence P g n hg

end WP.HigherOrder
