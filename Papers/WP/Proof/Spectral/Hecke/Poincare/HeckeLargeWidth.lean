import Papers.WP.Proof.Spectral.Hecke.Poincare.HeckeAbscissaEstimates

/-! The exact remainder at large width, and the limiting critical exponent,
from the two scalar envelopes of the original Poincaré series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

theorem actual_heckeExponent_tendsto_half : Tendsto heckeExponent atTop (𝓝 (1/2)) := by
  have hA : Tendsto (fun w : ℝ => w-4) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using
      (tendsto_atTop_add_const_right atTop (-4:ℝ) tendsto_id)
  have hInv : Tendsto (fun w : ℝ => (w-4)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_const_nhds.div_atTop hA : Tendsto (fun w : ℝ => 1/(w-4)) atTop (𝓝 0))
  have hB : Tendsto (fun w : ℝ => 1/2+(w-4)⁻¹) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add hInv :
        Tendsto (fun w : ℝ => 1/2+(w-4)⁻¹) atTop (𝓝 ((1/2:ℝ)+0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with w hw
    exact (hecke_exponent_gt_half hw).le
  · filter_upwards [eventually_gt_atTop (4:ℝ)] with w hw
    exact hecke_exponent_explicit_upper hw

theorem actual_heckeExponent_large_width :
    ∃ C W : ℝ, 0 < C ∧ 2 < W ∧ ∀ w : ℝ, W ≤ w →
      |heckeExponent w - (1/2 + w⁻¹)| ≤ C * w ^ (-2 : ℤ) * Real.log w := by
  refine ⟨8,Real.exp 2+8,by norm_num,by linarith [Real.exp_pos (2:ℝ)],?_⟩
  intro w hw
  have hw₈ : 8 < w := by linarith [Real.exp_pos (2:ℝ)]
  have hw₀ : 0 < w := by linarith
  have hLog2 : 2 ≤ Real.log w := by
    have h := Real.log_le_log (Real.exp_pos (2:ℝ)) (show Real.exp 2 ≤ w by linarith)
    rwa [Real.log_exp] at h
  have hLog : 1 ≤ Real.log w := by linarith
  have hLog' : 0 ≤ Real.log w := by linarith
  have hLogNext : Real.log (w+1) ≤ 2*Real.log w := by
    calc
      _ ≤ Real.log (w*w) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul hw₀.ne' hw₀.ne']; ring
  let d := w+1+2*Real.log (w+1)
  have hD : w ≤ d := by
    have h := Real.log_nonneg (show 1 ≤ w+1 by linarith)
    dsimp [d]
    linarith
  have hd₀ : 0 < d := hw₀.trans_le hD
  have hLeft : w⁻¹-d⁻¹ ≤ 8*(w^2)⁻¹*Real.log w := by
    have hDen : 0 < w*d := mul_pos hw₀ hd₀
    have hN : d-w ≤ 5*Real.log w := by
      dsimp [d]
      linarith
    have hdif : w⁻¹-d⁻¹ = (d-w)/(w*d) := by
      field_simp [hw₀.ne',hd₀.ne']
    rw [hdif]
    calc
      _ ≤ (5*Real.log w)/(w*d) := div_le_div_of_nonneg_right hN hDen.le
      _ ≤ (5*Real.log w)/(w*w) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hw₀ hw₀) (mul_le_mul_of_nonneg_left hD hw₀.le)
      _ = 5*(w^2)⁻¹*Real.log w := by rw [pow_two,div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (sq_nonneg _))) hLog'
  have hRight : (w-4)⁻¹-w⁻¹ ≤ 8*(w^2)⁻¹*Real.log w := by
    have hW : 0 < w-4 := by linarith
    have hdif : (w-4)⁻¹-w⁻¹ = 4/((w-4)*w) := by
      field_simp [hW.ne',hw₀.ne']; ring
    rw [hdif]
    calc
      _ ≤ 4/((w/2)*w) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hw₀.le)
      _ = 8*(w^2)⁻¹ := by field_simp [hw₀.ne']; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hLog
  have hZ : w ^ (-2 : ℤ) = (w^2)⁻¹ := by
    rw [zpow_neg]
    norm_num
  rw [hZ,abs_le]
  have hLow := hecke_exponent_explicit_lower (show 2 ≤ w by linarith)
  have hUp := hecke_exponent_explicit_upper (show 4 < w by linarith)
  change 1/2+d⁻¹ ≤ heckeExponent w at hLow
  exact ⟨by linarith,by linarith⟩

#print axioms actual_heckeExponent_tendsto_half
#print axioms actual_heckeExponent_large_width

end WP.V5.Spectral.HeckePoincareProof
