import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Volumes.OriginNormalization
import Papers.WP.Proof.Volumes.FirstCorrection.FirstCorrectionProved
import Papers.WP.Proof.Volumes.VolumeContraction

/-! The classical fixed-cusp coefficients in the common MZ factorial scale.
The universal leading constant remains unknown here. Its identification as one
is a separate paper conclusion and is not imported into this external target. -/
noncomputable section
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder.Repr2
open WP

/-- The finite first-coefficient rule. Only n=0,1,2 is asserted asymptotically
below; no uniformity in n or growing-order statement is included. -/
def fixedCuspFirstCoefficient (n : ℕ) : ℝ :=
  7/12-17/(6*Real.pi^2)+
    ∑ j ∈ Finset.range n, (2/Real.pi^2-1/4-(j:ℝ)/Real.pi^2)

/- The source statement above leaves its leading constant unspecified. The
   proof below now derives the estimate from the independently established
   marked expansion, with the witness 1 in fixedCuspLeadingScale. -/
open WP.HigherOrder Filter
open scoped Topology

private lemma fixed_scale_step (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) :
    volumeModel P g n / fixedCuspLeadingScale g n =
      cuspCorrection P g n 0 *
        (volumeModel P g (n+1) / fixedCuspLeadingScale g (n+1)) := by
  have hV (p : ℕ) : volumeModel P g p = (4:ℝ)^(dimension g p) * W P g p 0 / 4^g := by
    rw [volumeModel_eq_scaled_normalized_zero_contraction, W]
    field_simp
  have hs : fixedCuspLeadingScale g (n+1) =
      4 * Real.pi^2 * (complexity g n : ℝ) * fixedCuspLeadingScale g n := by
    have hc : complexity g n = (2*g+n-3)+1 := by unfold complexity; omega
    have hi : 2*g+(n+1)-3 = (2*g+n-3)+1 := by omega
    rw [fixedCuspLeadingScale, fixedCuspLeadingScale, hi, hc, Nat.factorial_succ, pow_succ]
    push_cast
    ring
  have hd : dimension g (n+1) = dimension g n + 1 := by unfold dimension; omega
  have hw := (W_pos P g (n+1) (by omega) (by unfold Stable; omega) 0 ⟨le_rfl, y₀_pos.le⟩).ne'
  have hc : 0 < (complexity g n : ℝ) := by
    exact_mod_cast (show 0 < complexity g n by unfold complexity; omega)
  rw [hV, hV, hs, hd, pow_succ, cuspCorrection, A_zero_parameter]
  field_simp [Real.pi_ne_zero]

private lemma fixed_scale_two (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    volumeModel P g 2 / fixedCuspLeadingScale g 2 = actualMarkedRatio P g 2 := by
  have hs : Stable g 1 := by unfold Stable; omega
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hc : (complexity g 1:ℝ) = 2*(g:ℝ)-1 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd : (complexity g 2:ℝ) = 2*(g:ℝ) := by simp [complexity]
  have hw : 0 < cuspCorrection P g 1 0 := by
    have hw1 := W_pos P g 1 le_rfl hs 0 ⟨le_rfl, y₀_pos.le⟩
    have hw2 := W_pos P g 2 (by omega) (by unfold Stable; omega) 0 ⟨le_rfl, y₀_pos.le⟩
    have hh : 0 < (complexity g 1:ℝ) := by linarith
    rw [cuspCorrection, A_zero_parameter]
    norm_num only [Nat.reduceAdd]
    positivity
  have hL : 0 < leadingVolume g 1 := by
    rw [← markedModel_one_zero_leading g (by omega)]
    have hm := markedModel_pos_parameter g 1 hs 0 ⟨le_rfl, y₀_pos⟩
    positivity
  have hr : Real.sqrt ((2*(g:ℝ)-1)/(2*(g:ℝ))) * Real.sqrt (1+1/(2*(g:ℝ)-1)) = 1 := by
    rw [← Real.sqrt_mul (by exact div_nonneg (by linarith) (by linarith))]
    have e : (2*(g:ℝ)-1)/(2*(g:ℝ)) * (1+1/(2*(g:ℝ)-1)) = 1 := by
      field_simp [show (g:ℝ) ≠ 0 by linarith, show 2*(g:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [e, Real.sqrt_one]
  apply mul_left_cancel₀ hw.ne'
  calc
    _ = volumeModel P g 1 / fixedCuspLeadingScale g 1 := (fixed_scale_step P g 1 hg).symm
    _ = actualMarkedRatio P g 1 * Real.sqrt (1+1/(2*(g:ℝ)-1)) := by
      rw [← leadingVolume_one_over_fixed_scale g hg, actualMarkedRatio, ← volume_one_over_leading P g hg]
      field_simp
    _ = _ := by
      rw [actualMarkedRatio_cusp P g 1 le_rfl hs, hc, show 1+1=(2:ℕ) from rfl, hd]
      linear_combination cuspCorrection P g 1 0 * actualMarkedRatio P g 2 * hr

private lemma cusp_second (P : PsiTheory) (n : ℕ) :
    Analysis.SecondOrderSequence (fun g => (complexity g n:ℝ))
      (fun g => cuspCorrection P g n 0) (cuspCoefficient P 0 n 1)
        (cuspCoefficient P 0 n 2) := by
  by_cases hn : 1 ≤ n
  · exact actualCusp_secondOrder P n hn
  obtain rfl : n = 0 := by omega
  obtain ⟨C,B,c,N,hC,hB,hc,herr⟩ := unmarked_cusp_gevrey_two_sequence P
  have hs := Analysis.complexity_real_tendsto_atTop 0
  apply Analysis.SecondOrderSequence.of_remainder (C := C*B^3*36) hs
  filter_upwards [eventually_ge_atTop N, hs.eventually (eventually_ge_atTop ((2/c)^2))]
    with g hg hlarge
  obtain ⟨hh,he⟩ := herr g hg
  have hw : (2:ℝ) ≤ c*Real.sqrt (complexity g 0:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlarge (sq_nonneg c)
    have heq : c^2*(2/c)^2 = 4 := by field_simp; norm_num
    rw [heq] at ht
    have := Real.sq_sqrt hh.le
    have := mul_nonneg hc.le (Real.sqrt_nonneg (complexity g 0:ℝ))
    nlinarith
  have h := he 2 (by simpa using hw)
  norm_num [Analysis.inversePowerTruncation, formalCusp, Finset.sum_range_succ] at h
  exact h

private lemma first_two_value :
    fixedCuspFirstCoefficient 2 = 1/12+1/(6*Real.pi^2) := by
  norm_num [fixedCuspFirstCoefficient, Finset.sum_range_succ]
  ring

private lemma first_step (n : ℕ) :
    fixedCuspFirstCoefficient (n+1)-fixedCuspFirstCoefficient n =
      2/Real.pi^2-1/4-(n:ℝ)/Real.pi^2 := by
  simp only [fixedCuspFirstCoefficient, Finset.sum_range_succ]
  ring

private lemma fixed_scale_second (P : PsiTheory) (n : ℕ) (hn : n ≤ 2) :
    ∃ b, Analysis.SecondOrderSequence (fun g => 2*(g:ℝ))
      (fun g => volumeModel P g n / fixedCuspLeadingScale g n)
      (2*fixedCuspFirstCoefficient n) b := by
  let h : ℕ → ℝ := fun g => 2*(g:ℝ)
  let F : ℕ → ℕ → ℝ := fun p g => volumeModel P g p / fixedCuspLeadingScale g p
  let Jet (p : ℕ) := ∃ b, Analysis.SecondOrderSequence h (F p) (2*fixedCuspFirstCoefficient p) b
  have hs : Tendsto h atTop atTop := by
    simpa [h, complexity] using Analysis.complexity_real_tendsto_atTop 2
  have h2 : Jet 2 := by
    refine ⟨markedCoefficient P 2 2 0, ?_⟩
    have hm := actualMarkedRatio_secondOrder P 2 (by omega)
    rw [markedCoefficient_two_first_exact_proved] at hm
    have ha : 2*fixedCuspFirstCoefficient 2 = 1/6+1/(3*Real.pi^2) := by
      rw [first_two_value]
      ring
    rw [ha]
    apply hm.congr'
    filter_upwards [eventually_ge_atTop 2] with g hg
    simp only [h, F, fixed_scale_two P g hg, complexity, Nat.add_sub_cancel,
      Nat.cast_mul, Nat.cast_ofNat]
  have step (p : ℕ) (hp : Jet (p+1)) : Jet p := by
    obtain ⟨b,hb⟩ := hp
    have hc : Analysis.SecondOrderSequence (fun g => h g - (2-(p:ℝ)))
        (fun g => cuspCorrection P g p 0) (cuspCoefficient P 0 p 1)
          (cuspCoefficient P 0 p 2) := by
      apply (cusp_second P p).congr'
      filter_upwards [eventually_ge_atTop 2] with g hg
      have hh : (complexity g p:ℝ) = h g - (2-(p:ℝ)) := by
        unfold complexity h
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hh]
    have hm := ((Analysis.SecondOrderSequence.shift hs hc).mul hs hb)
    have ha : cuspCoefficient P 0 p 1 + 2*fixedCuspFirstCoefficient (p+1) =
        2*fixedCuspFirstCoefficient p := by
      rw [cuspCoefficient_one P p 0 ⟨le_rfl, y₀_pos.le⟩, transportBeta_zero_parameter_proved]
      linear_combination 2 * first_step p
    rw [ha] at hm
    refine ⟨_, hm.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with g hg
    simp only [F, fixed_scale_step P g p hg]
  interval_cases n
  · exact step 0 (step 1 h2)
  · exact step 1 h2
  · exact h2

/-- The fixed-two-cusp value and its two fixed-cusp differences, with the exact
second-order classical remainder in one common, unidentified leading scale. -/
theorem fixed_cusp_first_coefficient_complete (P : PsiTheory) :
    fixedCuspFirstCoefficient 2 = 1/12+1/(6*Real.pi^2) ∧
    fixedCuspFirstCoefficient 0 = 7/12-17/(6*Real.pi^2) ∧
    (∀ n : ℕ, n ≤ 1 →
      fixedCuspFirstCoefficient (n+1)-fixedCuspFirstCoefficient n =
        2/Real.pi^2-1/4-(n:ℝ)/Real.pi^2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, n ≤ 2 →
      ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
        |volumeModel P g n/(c*fixedCuspLeadingScale g n)-
          (1+fixedCuspFirstCoefficient n/(g:ℝ))| ≤ C/(g:ℝ)^2) := by
  refine ⟨first_two_value, by simp [fixedCuspFirstCoefficient], fun n _ => first_step n,
    1, by norm_num, ?_⟩
  intro n hn
  obtain ⟨b,hb⟩ := fixed_scale_second P n hn
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hb 1 one_pos
  refine ⟨(|b| + 1)/4, by positivity, max N 2, le_max_right _ _, ?_⟩
  intro g hg
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have he := hN g (by omega)
  rw [Real.dist_eq] at he
  rw [one_mul]
  have hbound := (abs_sub_abs_le_abs_sub _ _).trans he.le
  apply (le_div_iff₀ (by positivity : 0 < (g:ℝ)^2)).mpr
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
    sub_sub] at hbound
  nlinarith only [hbound]

end WP.V5.Task2.HigherOrder.Repr2
