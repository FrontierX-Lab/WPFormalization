import Papers.WP.Proof.Analysis.KernelRoucheBoundary
/-! The exact printed O(1/N) quotient rate, rather than only a fixed Rouche
smallness estimate, on all sufficiently large half-integer pi circles. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicRateProof
open Set WP.Analysis

lemma characteristic_correction_inverse_radius (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (t : ℂ) (ht : (100:ℝ) ≤ ‖t‖) :
    ‖characteristicCorrection Y t‖ ≤ 6/‖t‖ := by
  have hYmax : Y ≤ 3/2 := hY.2.trans y₀_lt_three_halves.le
  have ht0 : 0 < ‖t‖ := by linarith
  have hext : 4*Y < ‖t‖^2 := by nlinarith
  have hsqrt : ‖t‖/2 ≤ Real.sqrt (‖t‖^2-4*Y) := by
    apply (Real.le_sqrt (by positivity) (by nlinarith)).mpr
    nlinarith
  have hspos : 0 < Real.sqrt (‖t‖^2-4*Y) := lt_of_lt_of_le (by positivity) hsqrt
  have hXR : XR Y ≤ Y := XR_le_self_interval Y ⟨hY.1,by linarith⟩
  calc
    _ ≤ 2*XR Y/Real.sqrt (‖t‖^2-4*Y) := characteristicCorrection_norm_le Y hY t hext
    _ ≤ 3/Real.sqrt (‖t‖^2-4*Y) := div_le_div_of_nonneg_right (by linarith) hspos.le
    _ ≤ 3/(‖t‖/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
    _ = 6/‖t‖ := by ring

lemma characteristic_inverse_sqrt_rate (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (t : ℂ) (ht : (100:ℝ) ≤ ‖t‖) :
    ‖(characteristicRoot t Y)⁻¹‖ ≤ 2 ∧
      ‖(characteristicRoot t Y)⁻¹-1‖ ≤ 12/‖t‖^2 := by
  let w : ℂ := 4*(Y:ℂ)/t^2
  have hYmax : Y ≤ 3/2 := hY.2.trans y₀_lt_three_halves.le
  have ht0 : 0 < ‖t‖ := by linarith
  have hw : ‖w‖ ≤ 6/‖t‖^2 := by
    dsimp [w]
    rw [norm_div,norm_mul,norm_pow]
    norm_num only [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg hY.1]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hwsmall : ‖w‖ ≤ (1/2:ℝ) := hw.trans (by
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    nlinarith)
  refine ⟨complex_sqrt_inverse_norm w hwsmall,?_⟩
  exact (complex_sqrt_inverse_sub_one_norm w hwsmall).trans
    ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

lemma characteristic_quotient_inverse_radius (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (N : ℕ) (t : ℂ) (hlarge : (100:ℝ) ≤ ‖t‖)
    (ht : ‖t‖=((N:ℝ)+1/2)*Real.pi) :
    ‖K Y ((t^2-4*Y)/2)/K 0 (t^2/2)-1‖ ≤ 60/‖t‖ := by
  have htpos : 0 < ‖t‖ := by linarith
  have ht0 : t ≠ 0 := norm_pos_iff.mp htpos
  have hext : 4*Y < ‖t‖^2 := by
    have hYmax : Y ≤ 3/2 := hY.2.trans y₀_lt_three_halves.le
    nlinarith
  let q := characteristicRoot t Y
  let c := characteristicCorrection Y t
  have hq : q ≠ 0 := characteristicRoot_ne_zero t Y
    (characteristic_slit_of_norm Y hY.1 t hext Y ⟨hY.1,le_rfl⟩)
  have hsin := complex_sin_circle_lower N t ht
  have hsin0 : Complex.sin t ≠ 0 := by
    intro he
    rw [he,norm_zero] at hsin
    norm_num at hsin
  have hsine : t*K 0 (t^2/2)=Complex.sin t := by
    simpa only [K,rootKernel] using rootKernel_sine t
  have hK0 : K 0 (t^2/2) ≠ 0 := by
    intro he
    rw [he,mul_zero] at hsine
    exact hsin0 hsine.symm
  have hid := complex_characteristic_identity Y hY.1 t hext
  change t*q*K Y ((t^2-4*Y)/2)=Complex.sin t-c at hid
  have he : K Y ((t^2-4*Y)/2)/K 0 (t^2/2)-1 =
      (q⁻¹-1)-q⁻¹*c/Complex.sin t := by
    field_simp [hK0,hq,hsin0]
    linear_combination K 0 (t^2/2)*hid-q*K Y ((t^2-4*Y)/2)*hsine
  have hb := characteristic_inverse_sqrt_rate Y hY t hlarge
  have hc := characteristic_correction_inverse_radius Y hY t hlarge
  rw [he]
  calc
    _ ≤ ‖q⁻¹-1‖+‖q⁻¹*c/Complex.sin t‖ := norm_sub_le _ _
    _ = ‖q⁻¹-1‖+‖q⁻¹‖*‖c‖/‖Complex.sin t‖ := by rw [norm_div,norm_mul]
    _ ≤ 12/‖t‖^2+2*(6/‖t‖)/(1/4:ℝ) := by
      apply add_le_add hb.2
      gcongr
      · exact hb.1
    _ ≤ 60/‖t‖ := by
      have hR : (1:ℝ) ≤ ‖t‖ := by linarith
      have hh : 1/‖t‖^2 ≤ 1/‖t‖ := by
        apply div_le_div_of_nonneg_left (by norm_num) htpos
        nlinarith
      calc
        _ = 12*(1/‖t‖^2)+48/‖t‖ := by ring
        _ ≤ 12*(1/‖t‖)+48/‖t‖ := add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 12)) le_rfl
        _ = 60/‖t‖ := by ring

theorem characteristic_large_circle_rate_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ Y ∈ Icc (0:ℝ) y₀, ∀ t : ℂ,
        ‖t‖ = ((N:ℝ)+1/2)*Real.pi →
        ‖K Y ((t^2-4*Y)/2) / K 0 (t^2/2) - 1‖ ≤ C/(N:ℝ) := by
  refine ⟨60,by norm_num,100,by norm_num,?_⟩
  intro N hN Y hY t ht
  have hNR : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hR : (N:ℝ) ≤ ‖t‖ := by rw [ht];nlinarith [Real.pi_gt_three]
  exact (characteristic_quotient_inverse_radius Y hY N t (hNR.trans hR) ht).trans
    (div_le_div_of_nonneg_left (by norm_num) hNp hR)

end WP.V5.FoundationsCharacteristicRateProof
