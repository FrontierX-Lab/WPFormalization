import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PositiveLocalPinchingGreenRows
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalSignedEndGreenEnvelope

/-! The true separated scalar and normal rows have a single square
integrable majorant in the original signed physical area measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- At the opening, the exact compact-to-signed-end rows share a radial
majorant. The same bound applies to all angular representatives. -/
theorem actual_pinching_opening_rows_memLp_envelope (r R A B M : ℝ)
    (hr : 1/2 < r) (hr₁ : r < 1) (hA : 0 < A) (hB : B ≤ A/2) (hB₁ : B ≤ 1) (hM : 0 ≤ M) :
    ∃ W : ℝ → ℝ, MemLp W 2 volume ∧ ∀ z : ℂ, ∀ ell a b θ : ℝ,
      r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M → 0 ≤ ell → ell ≤ 1 → 2*ell ≤ A → A ≤ a →
      b ≤ B → Real.sqrt (ell^2+b^2) ≤ 1 ∨ b ≤ 0 →
      ‖pinchingSeparatedGreenRow z ell a b θ‖ + ‖pinchingSeparatedNormalRow z ell a b θ‖ ≤ ‖W b‖ := by
  obtain ⟨D,hD,hIn⟩ := inward_same_side_green_and_normal_rows_envelope r R A M hr hr₁ hA hM
  obtain ⟨E,hE,hOut⟩ := across_waist_green_and_normal_rows_envelope r R A M hr hA hM
  let C := max D E
  have hC : 0 ≤ C := hD.trans (le_max_left _ _)
  let W (b : ℝ) := C*physicalEndKernelEnvelope r |b|
  refine ⟨W,?_,?_⟩
  · change MemLp (C • (fun b : ℝ => physicalEndKernelEnvelope r |b|)) 2 volume
    exact (physical_signed_end_kernel_envelope_memLp r hr).const_smul C
  intro z ell a b θ hz hR hNorm he he₁ heA ha hbB hbV
  let α := Int.fract θ
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hθ : α+(Int.floor θ : ℝ)=θ := Int.fract_add_floor θ
  have hPer := pinching_separated_rows_add_integer z ell a b α (Int.floor θ)
  rw [hθ] at hPer
  have hW (b : ℝ) : 0 ≤ W b := by
    dsimp only [W,physicalEndKernelEnvelope]
    split <;> exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
  rw [hPer.1,hPer.2,Real.norm_of_nonneg (hW b)]
  by_cases hb : 0 < b
  · obtain ⟨hG,hN,hS⟩ := hIn z ell a b α hz hR hNorm he (by linarith) ha hb (hbB.trans hB)
      (hbV.resolve_right hb.not_ge) hα
    simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_left hb,W,
      abs_of_pos hb,physicalEndKernelEnvelope,ite_eq_left (hbB.trans hB₁)]
    exact (add_le_add (norm_tsum_le_tsum_norm hG) (norm_tsum_le_tsum_norm hN)).trans
      (hS.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  by_cases hActive : b < 0 ∧ 0 < ell
  · obtain ⟨hG,hN,hS⟩ := hOut z ell a (-b) α hz hR hNorm hActive.2 he₁ heA ha
      (neg_nonneg.mpr hActive.1.le) hα
    obtain ⟨hNear,hFar⟩ := across_waist_envelope_bound r ell (-b) hr hr₁ hActive.2 he₁
      (neg_pos.mpr hActive.1)
    have hV : ell^(2*r-1)*(Real.sqrt (ell^2+(-b)^2))^(-r) ≤ physicalEndKernelEnvelope r |b| := by
      rw [abs_of_neg hActive.1]
      unfold physicalEndKernelEnvelope
      split
      · exact hNear
      · exact hFar
    simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_right hb,ite_eq_left hActive,W]
    rw [mul_assoc] at hS
    exact (add_le_add (norm_tsum_le_tsum_norm hG) (norm_tsum_le_tsum_norm hN)).trans
      (hS.trans (mul_le_mul (le_max_right _ _) hV (by positivity) hC))
  · simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_right hb,
      ite_eq_right hActive,norm_zero,zero_add,W]
    exact hW b

/-- At any positive waist, local comparison employs the full signed
model with constant area density and a uniform square-integrable row. -/
theorem actual_positive_pinching_rows_memLp_envelope (δ L A A₁ B r R M : ℝ)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hA : 0 < A) (hAA : A ≤ A₁) (hB : 0 ≤ B) (hBA : B < A)
    (hr : 1/2 < r) (hM : 0 ≤ M) :
    ∃ W : ℝ → ℝ, MemLp W 2 volume ∧ ∀ (z : ℂ) (ell a b θ : ℝ),
      r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M → δ ≤ ell → ell ≤ L → A ≤ a → a ≤ A₁ → b ≤ B →
      ‖pinchingSeparatedGreenRow z ell a b θ‖ +
        ‖pinchingSeparatedNormalRow z ell a b θ‖ ≤ ‖W b‖ := by
  obtain ⟨C,hC,hBound⟩ := positive_local_pinching_green_row_term_bounds δ L A A₁ B r R M
    hδ hδL hA hAA hB hBA hr hM
  obtain ⟨_,_,hLat⟩ := shifted_quadratic_lattice_majorant r hr
  let lattice (n : ℤ) := (1+(n : ℝ)^2)^(-r)
  have hL : Summable lattice := by simpa only [lattice,one_pow,add_zero] using
    (hLat 1 0 le_rfl ⟨le_rfl,zero_le_one⟩).1
  let H := ∑' n, lattice n
  have hH : 0 ≤ H := tsum_nonneg (fun n => by dsimp only [lattice]; positivity)
  let W (b : ℝ) := (C*H)*(1+|b|)^(-r)
  refine ⟨W,?_,?_⟩
  · change MemLp ((C*H) • (fun b : ℝ => (1+|b|)^(-r))) 2 volume
    exact (positive_signed_end_kernel_envelope_memLp r hr).const_smul (C*H)
  intro z ell a b θ hz hR hNorm he heL ha ha₁ hbB
  let α := Int.fract θ
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hθ : |α| ≤ 1 := by simpa only [abs_of_nonneg hα.1] using hα.2
  have hθ' : α+(Int.floor θ : ℝ)=θ := Int.fract_add_floor θ
  have hPer := pinching_separated_rows_add_integer z ell a b α (Int.floor θ)
  rw [hθ'] at hPer
  rw [hPer.1,hPer.2]
  have hW (b : ℝ) : 0 ≤ W b := by dsimp only [W]; positivity
  rw [Real.norm_of_nonneg (hW b)]
  by_cases hb0 : b = 0
  · simp only [hb0,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,lt_irrefl,false_and,
      ite_false,norm_zero,zero_add]
    exact hW 0
  let σ (n : ℤ) (x : ℝ) := if 0 < b then sameSideCylinderDisplacement ell x b ((n : ℝ)+α)
    else acrossWaistAreaDisplacement ell x (-b) ((n : ℝ)+α)
  let K (n : ℤ) := freeHyperbolicResolventKernel z (σ n a)
  let D (n : ℤ) := ((deriv (σ n) a : ℝ) : ℂ)*deriv (freeHyperbolicResolventKernel z) (σ n a)
  let V := C*(1+|b|)^(-r)
  have hTerm (n : ℤ) : ‖K n‖+‖D n‖ ≤ V*lattice n :=
    hBound z ell a b α hz hR hNorm he heL ha ha₁ hbB hθ n
  have hG : Summable (fun n => ‖K n‖) := (hL.mul_left V).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hTerm n))
  have hD : Summable (fun n => ‖D n‖) := (hL.mul_left V).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hTerm n))
  have hSum : ‖∑' n, K n‖ + ‖∑' n, D n‖ ≤ W b := by
    refine (add_le_add (norm_tsum_le_tsum_norm hG) (norm_tsum_le_tsum_norm hD)).trans ?_
    rw [← hG.tsum_add hD]
    refine (Summable.tsum_le_tsum hTerm (hG.add hD) (hL.mul_left V)).trans_eq ?_
    rw [tsum_mul_left]
    dsimp only [H,V,W]
    ring
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · simpa only [K,D,σ,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
      acrossWaistNormalGreenTerm,ite_eq_right hb.not_gt,
      ite_eq_left (show b < 0 ∧ 0 < ell from ⟨hb,hδ.trans_le he⟩)] using hSum
  · simpa only [K,D,σ,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
      sameSideCylinderNormalTerm,ite_eq_left hb] using hSum

end WP.V5.Spectral.SchulzeExact
