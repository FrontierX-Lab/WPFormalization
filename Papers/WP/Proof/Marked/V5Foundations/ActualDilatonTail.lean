import Papers.WP.Proof.Marked.FirstDegreeLarge
import Papers.WP.Proof.Marked.DilatonMoments
/-! Actual order-twelve absolute moments control the printed large-degree
first-correction tail, uniformly over the closed deformation interval. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsDilatonTailProof
open Set

lemma fourth_root_cutoff (h d : ℕ) (_hh : 1 ≤ h)
    (hd : Real.rpow (h:ℝ) (1/4:ℝ) < d) : (h:ℝ)^2 ≤ ((d:ℝ)+1)^8 := by
  have hh0 : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  have hp : (Real.rpow (h:ℝ) (1/4:ℝ))^4 = (h:ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [←Real.rpow_mul_natCast hh0]
    norm_num
  have hfour : (h:ℝ) ≤ ((d:ℝ)+1)^4 := by
    rw [←hp]
    apply pow_le_pow_left₀ (Real.rpow_nonneg hh0 _) (by linarith : Real.rpow (h:ℝ) (1/4:ℝ) ≤ (d:ℝ)+1)
  have he := pow_le_pow_left₀ hh0 hfour 2
  simpa only [←pow_mul] using he

lemma quadratic_tail_budget (h d : ℕ) (Q z : ℝ) (hh : 1 ≤ h) (hQ : 0 ≤ Q)
    (hz : 0 ≤ z) (hbound : z ≤ Q*((d:ℝ)+1)^2)
    (hd : Real.rpow (h:ℝ) (1/4:ℝ) < d) :
    1+z/(h:ℝ) ≤ ((1+Q)/(h:ℝ)^2)*((d:ℝ)+1)^12 := by
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : 0 < (h:ℝ) := by linarith
  have hbase : (1:ℝ) ≤ (d:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hp2 : (1:ℝ) ≤ ((d:ℝ)+1)^2 := one_le_pow₀ hbase
  have hzdiv : z/(h:ℝ) ≤ z := (div_le_self hz hh1)
  have hf : 1+z/(h:ℝ) ≤ (1+Q)*((d:ℝ)+1)^2 := by nlinarith
  have hp8 := fourth_root_cutoff h d hh hd
  have hp10 : ((d:ℝ)+1)^10 ≤ ((d:ℝ)+1)^12 := pow_le_pow_right₀ hbase (by omega)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hh0)).mpr
  calc
    (1+z/(h:ℝ))*(h:ℝ)^2 ≤ ((1+Q)*((d:ℝ)+1)^2)*((d:ℝ)+1)^8 :=
      mul_le_mul hf hp8 (sq_nonneg _) (by positivity)
    _ = (1+Q)*((d:ℝ)+1)^10 := by ring
    _ ≤ (1+Q)*((d:ℝ)+1)^12 := mul_le_mul_of_nonneg_left hp10 (by positivity)

theorem dilaton_large_degree_first_correction_tail_proved (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → ∀ Y ∈ Icc (0:ℝ) y₀,
      (∑' d : ℕ, if Real.rpow (h:ℝ) (1/4:ℝ) < d then
        |canonicalDilatonCoefficient Y d| *
          (1+|degreeCorrection (d::List.replicate p 0) Y|/(h:ℝ)) else 0) ≤
            C/(h:ℝ)^2 := by
  obtain ⟨Q,hQ,hquad⟩ := degreeCorrection_uniform_quadratic_bound (p+1)
  obtain ⟨M,hM,hmoment⟩ := canonicalDilatonCoefficient_moment_tsum_uniform 12
  refine ⟨(1+Q)*M,by positivity,?_⟩
  intro h hh Y hY
  let f (d : ℕ) : ℝ := if Real.rpow (h:ℝ) (1/4:ℝ) < d then
        |canonicalDilatonCoefficient Y d| *
          (1+|degreeCorrection (d::List.replicate p 0) Y|/(h:ℝ)) else 0
  let a : ℝ := (1+Q)/(h:ℝ)^2
  have ha : 0 ≤ a := by dsimp [a];positivity
  have hdom (d : ℕ) : f d ≤ a*(((d:ℝ)+1)^12*|canonicalDilatonCoefficient Y d|) := by
    dsimp only [f]
    split_ifs with hd
    · have hδ : |degreeCorrection (d::List.replicate p 0) Y| ≤ Q*((d:ℝ)+1)^2 := by
        simpa only [List.length_cons,List.length_replicate,List.sum_cons,List.sum_replicate,nsmul_zero,add_zero]
          using hquad (d::List.replicate p 0) (by simp) Y hY
      have hb := quadratic_tail_budget h d Q |degreeCorrection (d::List.replicate p 0) Y|
        hh hQ.le (abs_nonneg _) hδ hd
      calc _ ≤ |canonicalDilatonCoefficient Y d| *(a*((d:ℝ)+1)^12) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
           _ = _ := by ring
    · positivity
  have hs := (canonicalDilatonCoefficient_moment_summable 12 Y hY).mul_left a
  have hf : Summable f := Summable.of_nonneg_of_le (fun d => by dsimp [f];split_ifs <;> positivity) hdom hs
  calc
    (∑' d : ℕ, f d) ≤ ∑' d : ℕ, a*(((d:ℝ)+1)^12*|canonicalDilatonCoefficient Y d|) := hf.tsum_le_tsum hdom hs
    _ = a*(∑' d : ℕ, ((d:ℝ)+1)^12*|canonicalDilatonCoefficient Y d|) := tsum_mul_left
    _ ≤ a*M := mul_le_mul_of_nonneg_left (hmoment Y hY) ha
    _ = ((1+Q)*M)/(h:ℝ)^2 := by dsimp [a];ring

end WP.V5.FoundationsDilatonTailProof
