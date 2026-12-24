import Papers.WP.Proof.HigherOrder.V5UnmarkedCuspChild
import Papers.WP.Proof.HigherOrder.V5DilatonExponentialMoment
import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.Analysis.GevreyOneSequence

/-! The actual p=0 dilaton scalar has a single-factorial expansion in the
one-marking child's complexity. This consumes the genuine all-order profile
remainder with its exponential degree weight, and includes invalid degrees. -/
noncomputable section
open Set Filter PowerSeries
open scoped Topology
namespace WP.HigherOrder.V5
lemma unmarked_cusp_child_gevrey_one_of_profile
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ))) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g L : ℕ, 2 ≤ g → 1 ≤ L →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |cuspCorrection P g 0 Y-
        ∑ j ∈ Finset.range L, PowerSeries.coeff j (complexityShift 1 (formalCusp P Y 0))/
          (complexity g 1:ℝ)^j| ≤ C*B^L*(L.factorial:ℝ)/(complexity g 1:ℝ)^L := by
  obtain ⟨Cm,hCm,hmoment⟩ := dilaton_exponential_abs_moment σ hσ
  obtain ⟨a,ha,hA⟩ := singleMarking_A_uniform_lower
  let C : ℝ := Cp*Cm/a
  let B : ℝ := Bp*((1+M)*Real.exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C,B,hC,hB,?_⟩
  intro g L hg hL Y hY
  have hs : Stable g 0 := by unfold Stable; omega
  have hs1 : Stable g 1 := by unfold Stable; omega
  have hc1 : 1 ≤ complexity g 1 := by unfold complexity; omega
  have hh : 0 < (complexity g 1:ℝ) := by exact_mod_cast (show 0 < complexity g 1 by omega)
  let h : ℝ := complexity g 1
  let D : ℝ := Cp*Bp^L*(1+M*L)^L/h^L
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he (l : ℕ) :
      |profile P g [l+1] Y-truncationValue (formalProfile P Y [l+1]) L (1/h)| ≤
        D*Real.exp (σ*((l+1:ℕ):ℝ)) := by
    have he := hprofile g [l+1] (by simp) (by simpa using hs1) (by simpa using hc1) L hL Y hY
    have ht : truncationValue (formalProfile P Y [l+1]) L (1/h) =
        ∑ j ∈ Finset.range L, profileCoefficient P Y [l+1] j/h^j := by
      simp only [truncationValue,formalProfile,PowerSeries.coeff_mk,div_pow,one_pow,mul_one_div]
    rw [ht]
    simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,
      List.sum_cons,List.sum_nil,Nat.add_zero] using he
  have hsum := child_actual_cusp_remainder_hasSum P g 0 L hs Y (1/h) hY
  simp only [List.replicate_zero] at hsum
  have herr := weighted_child_error_bound Y σ D Cm _ hD
    (fun l => profile P g [l+1] Y-truncationValue (formalProfile P Y [l+1]) L (1/h))
    he hsum (hmoment Y hY).1 (hmoment Y hY).2
  have hAi : |(A Y)⁻¹| ≤ 1/a := by
    rw [abs_inv,abs_of_pos (ha.trans_le (hA Y hY)),←one_div]
    exact one_div_le_one_div_of_le ha (hA Y hY)
  have hfac : (1+M*L)^L ≤ ((1+M)*Real.exp 1)^L*(L.factorial:ℝ) :=
    Analysis.V5.fixed_marking_order_factorial_bound 1 M zero_le_one hM L hL
  have hDfac : D ≤ Cp*B^L*(L.factorial:ℝ)/h^L := by
    calc
      D ≤ Cp*Bp^L*(((1+M)*Real.exp 1)^L*(L.factorial:ℝ))/h^L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) (pow_nonneg hh.le _)
      _ = _ := by dsimp [B]; simp only [mul_pow]; ring
  have hbound : |(A Y)⁻¹| *D*Cm ≤ C*B^L*(L.factorial:ℝ)/h^L := by
    calc
      _ ≤ (1/a)*(Cp*B^L*(L.factorial:ℝ)/h^L)*Cm := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hAi hDfac hD (by positivity)) hCm.le
      _ = _ := by dsimp [C]; ring
  simpa only [truncationValue,div_pow,one_pow,mul_one_div] using herr.trans hbound

lemma unmarked_cusp_shifted_gevrey_one_sequence_of_profile
    (P : PsiTheory) (σ Cp Bp M : ℝ) (hσ : σ < Real.log 2)
    (hCp : 0 < Cp) (hBp : 0 < Bp) (hM : 0 ≤ M)
    (hprofile : ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0:ℝ) y₀,
      |profile P g d Y-
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j/(complexity g d.length:ℝ)^j| ≤
        Cp*Bp^L*((d.length:ℝ)+M*L)^L/(complexity g d.length:ℝ)^L*
          Real.exp (σ*(d.sum:ℝ))) :
    Analysis.GevreyOneSequence (fun g => (complexity g 1:ℝ))
      (fun g => cuspCorrection P g 0 0) (complexityShift 1 (formalCusp P 0 0)) := by
  obtain ⟨C,B,hC,hB,herr⟩ := unmarked_cusp_child_gevrey_one_of_profile P σ Cp Bp M hσ hCp hBp hM hprofile
  refine ⟨C,B,1,2,hC,hB,zero_lt_one,?_⟩
  intro g hg
  have hh : 0 < (complexity g 1:ℝ) := by exact_mod_cast (show 0 < complexity g 1 by unfold complexity; omega)
  refine ⟨hh,?_⟩
  intro K _hK
  simpa only [Analysis.inversePowerTruncation] using herr g (K+1) hg (by omega) 0 ⟨le_rfl,y₀_pos.le⟩
end WP.HigherOrder.V5
