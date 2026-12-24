import Papers.WP.Proof.HigherOrder.ComplexTriangular

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma normalized_background_noncritical (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0) :
    normalized P g d Y =
      if Stable g d.length ∧ d.sum ≤ dimension g d.length then
        (d.map (fun k => (oddFactorial k:ℝ))).prod *
        ∑ l ∈ backgrounds (deficit g d), pure P g (d++backgroundDegrees l)*
          ∏ i : Fin (deficit g d),
            ((-(iteratedDeriv (i.val+2) X Y).re)*r Y^(i.val+1)/a Y)^(l i)/(l i).factorial
      else 0 := by
  unfold normalized
  rw [ite_eq_right hy]
  unfold shifted
  by_cases hs : Stable g d.length ∧ d.sum ≤ dimension g d.length
  · rw [ite_eq_left hs,ite_eq_left hs]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hd := (mem_backgrounds_iff (deficit g d) l).mp hl
    have he := background_scale_product (complexity g d.length)
      (fun i : Fin (deficit g d) => -(iteratedDeriv (i.val+2) X Y).re)
      (fun i : Fin (deficit g d) => i.val+1) l (a Y) (r Y) ha
    rw [hd] at he
    linear_combination ((d.map (fun k => (oddFactorial k:ℝ))).prod*pure P g (d++backgroundDegrees l))*he
  · simp only [ite_eq_right hs,mul_zero]

lemma normalizedBackgroundTime_noncritical (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0) (i : ℕ) :
    normalizedBackgroundTime Y i = (-(iteratedDeriv (i+2) X Y).re)*r Y^(i+1)/a Y := by
  unfold normalizedBackgroundTime
  rw [realCoeff_barK_interior Y hy,show i+1+1=i+2 by omega]
  have ho : (oddFactorial (i+1):ℝ) ≠ 0 := by exact_mod_cast (oddFactorial_pos (i+1)).ne'
  field_simp

lemma finite_background_normalized_noncritical (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0) (hs : Stable g d.length)
    (hd : d.sum ≤ dimension g d.length) (N B : ℕ)
    (hN : deficit g d ≤ N) (hB : deficit g d ≤ B) :
    finiteBackgroundAmplitude P g (d.map Int.ofNat) B (deficit g d)
      (fun i : Fin N => normalizedBackgroundTime Y i.val) = normalized P g d Y := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [normalized_background_noncritical P g d Y hy ha,ite_eq_left ⟨hs,hd⟩]
  unfold finiteBackgroundAmplitude
  have hw : doubleWeight (d.map Int.ofNat) = (d.map (fun k => (oddFactorial k:ℝ))).prod := by
    simp [doubleWeight,List.map_map,Function.comp_def]
  simp only [normalizedBackgroundTime_noncritical Y hy ha]
  rw [hw,sum_backgroundVectors_zeroExtend (deficit g d) s B hB]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [backgroundDegrees_zeroExtend,background_weight_zeroExtend]
  simp only [pure,List.map_append,Fin.val_castAdd]

lemma complexNormalized_restrict_noncritical (P : PsiTheory) (R : ℂ → ℂ) (Y : ℝ)
    (hy : Y ≠ y₀) (ha : a Y ≠ 0)
    (hK : ∀ n, WP.Analysis.regularizedKernelCoeff K R n (Y:ℂ) = WP.coeff (barK Y) n)
    (g : ℕ) (d : List ℕ) :
    WP.Analysis.complexNormalized P R g d (Y:ℂ) = (normalized P g d Y:ℂ) := by
  have htime : ∀ i, WP.Analysis.complexBackgroundTime R i (Y:ℂ) = (normalizedBackgroundTime Y i:ℂ) := by
    intro i
    unfold WP.Analysis.complexBackgroundTime
    rw [hK (i+1)]
    have hr : WP.coeff (barK Y) (i+1) = (realCoeff (barK Y) (i+1):ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using barK_realCoefficients Y (i+1)
    rw [hr]
    simp only [normalizedBackgroundTime,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
  by_cases hs : Stable g d.length
  · by_cases hd : d.sum ≤ dimension g d.length
    · rw [WP.Analysis.complexNormalized,ite_eq_left ⟨hs,hd⟩]
      have ht : (fun i : Fin (deficit g d+1) => WP.Analysis.complexBackgroundTime R i.val (Y:ℂ)) =
          (fun i => (normalizedBackgroundTime Y i.val:ℂ)) := funext (fun i => htime i.val)
      rw [ht,WP.Analysis.complexBackgroundAmplitude_ofReal]
      congr 1
      exact finite_background_normalized_noncritical P g d Y hy ha hs hd _ _ (by omega) le_rfl
    · rw [WP.Analysis.complexNormalized,ite_eq_right (by tauto),normalized_excess P g d Y (by omega)]
      norm_num
  · rw [WP.Analysis.complexNormalized,ite_eq_right (by tauto),normalized_unstable P g d Y hs]
    norm_num

end WP.HigherOrder.V5
