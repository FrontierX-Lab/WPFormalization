import Papers.WP.Proof.Spectral.Hecke.Scalar.DeficitTailEstimate
/-! The literal sqrt(4+y) coordinate retains the precise printed -3/2
power and yields an all-y majorant. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma inverse_three_halves (y:ℝ) (hy:0 < y) :
    y^(-(3/2:ℝ))=1/(y*sqrt y) := by
  rw [rpow_neg hy.le,show (3/2:ℝ)=1+1/2 by norm_num,rpow_add hy,rpow_one,←sqrt_eq_rpow]
  simp only [one_div]

lemma actual_edge_profile_tail :
    ∃ C Y:ℝ,0 < C ∧ 1 < Y ∧ ∀y:ℝ,Y ≤ y →
      |edgeProfile y-y⁻¹| ≤ C*y^(-(3/2:ℝ))*log y := by
  obtain ⟨D,W,hD,hW,hTail⟩ := actual_deficit_tail_estimate
  let Y := max (W^2+1) (exp 1+4)
  have hY4 : 4 < Y := by dsimp [Y];have h:=le_max_right (W^2+1) (exp 1+4);linarith [exp_pos (1:ℝ)]
  refine ⟨D+4,Y,by positivity,by linarith,?_⟩
  intro y hy
  have hyp : 0 < y := by linarith
  have hy4 : 4 ≤ y := by linarith
  have hyW : W^2 ≤ y := by have hh:= (le_max_left (W^2+1) (exp 1+4)).trans hy;linarith
  have hyExp : exp 1 ≤ y := by have hh:= (le_max_right (W^2+1) (exp 1+4)).trans hy;linarith
  have hlog1 : 1 ≤ log y := (le_log_iff_exp_le hyp).mpr hyExp
  have hsy : 0 < sqrt y := sqrt_pos.mpr hyp
  have hsy2 : sqrt y^2=y := sq_sqrt hyp.le
  have hsyle : sqrt y ≤ y := (sqrt_le_left hyp.le).mpr (by nlinarith)
  let w := sqrt (4+y)
  have hwp : 0 < w := sqrt_pos.mpr (by linarith)
  have hw2 : w^2=4+y := sq_sqrt (by linarith)
  have hwW : W ≤ w := le_sqrt_of_sq_le (by linarith)
  have hwy : w ≤ y := (sqrt_le_left hyp.le).mpr (by nlinarith)
  have hLog : log w ≤ log y := log_le_log hwp hwy
  have hsw : sqrt y ≤ w := sqrt_le_sqrt (by linarith)
  have hDen : y*sqrt y ≤ w^3 := by
    calc
      _ ≤ w^2*sqrt y := mul_le_mul_of_nonneg_right (by linarith) hsy.le
      _ ≤ w^2*w := mul_le_mul_of_nonneg_left hsw (sq_nonneg w)
      _ = _ := by ring
  have hQ := (hTail w hwW).1
  have hQ' : |edgeProfile y-w⁻¹^2| ≤ D*log y/(y*sqrt y) := by
    change |heckeDeficit w-w⁻¹^2| ≤ _
    calc
      _ ≤ D*log w/w^3 := hQ
      _ ≤ D*log y/w^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hD.le) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
  have hi : w⁻¹^2=(4+y)⁻¹ := by rw [inv_pow,hw2]
  have hGap : |w⁻¹^2-y⁻¹|=4/(y*(4+y)) := by
    rw [hi,show (4+y)⁻¹-y⁻¹= -(4/(y*(4+y))) by field_simp;ring,abs_neg,abs_of_nonneg (by positivity)]
  have hGapBound : |w⁻¹^2-y⁻¹| ≤ 4*log y/(y*sqrt y) := by
    rw [hGap]
    calc
      _ ≤ 4/(y*sqrt y) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith : sqrt y ≤ 4+y) hyp.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ |edgeProfile y-w⁻¹^2|+|w⁻¹^2-y⁻¹| := abs_sub_le _ _ _
    _ ≤ D*log y/(y*sqrt y)+4*log y/(y*sqrt y) := add_le_add hQ' hGapBound
    _ = _ := by rw [inverse_three_halves y hyp];ring

lemma actual_edge_profile_majorant :
    ∃ C:ℝ,0 < C ∧ ∀y:ℝ,0 ≤ y → edgeProfile y ≤ C/(1+y) := by
  obtain ⟨D,W,hD,hW,hTail⟩ := actual_deficit_tail_estimate
  let Y := W^2+1
  let C := max (D+1) ((1+Y)/4)
  have hC : 0 < C := (by positivity : 0 < D+1).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro y hy
  have hyp : 0 < 1+y := by linarith
  by_cases hsmall:y ≤ Y
  · apply (le_div_iff₀ hyp).mpr
    have hb := (edgeProfile_bounds y hy).2
    have hY : (1+Y)/4 ≤ C := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hb hyp.le]
  · have hbig : Y < y := lt_of_not_ge hsmall
    let w := sqrt (4+y)
    have hwW : W ≤ w := le_sqrt_of_sq_le (by dsimp [Y] at hbig;linarith)
    have hw2 : w^2=4+y := sq_sqrt (by linarith)
    have hB := (hTail w hwW).2
    change edgeProfile y ≤ _
    change edgeProfile y ≤ (D+1)/w^2 at hB
    rw [hw2] at hB
    exact hB.trans ((div_le_div_of_nonneg_left (by positivity : 0 ≤ D+1) hyp (by linarith)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hyp.le))

end WP.V5.Spectral.HeckeScalarProof
