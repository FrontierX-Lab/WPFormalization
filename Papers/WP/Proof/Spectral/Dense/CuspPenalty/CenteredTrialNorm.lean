import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount

/-! The exact rank-one norm loss in Appendix P.2, on the original
disjoint trial vectors. No spectral analytic input is used here. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset Set
open scoped InnerProductSpace BigOperators

namespace WP.V5.DenseGeometry
open WP.V5.Stage1.FixedEnergy

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The literal orthogonal subtraction used to center the cap trial. -/
def centerCapTrial (e : E) : E →ₗ[ℂ] E :=
  LinearMap.id - (innerₛₗ ℂ e : E →ₗ[ℂ] ℂ).smulRight (((‖e‖^2:ℝ):ℂ)⁻¹ • e)

theorem centerCapTrial_apply (e x : E) :
    centerCapTrial e x = x-(inner ℂ e x/((‖e‖^2:ℝ):ℂ)) • e := by
  change x-inner ℂ e x • (((‖e‖^2:ℝ):ℂ)⁻¹ • e) = _
  rw [smul_smul,div_eq_mul_inv]

theorem centerCapTrial_inner_zero {e : E} (he : e ≠ 0) (x : E) :
    inner ℂ e (centerCapTrial e x) = 0 := by
  have h : ((‖e‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_pos (norm_pos_iff.mpr he) _).ne'
  have hi : inner ℂ e e = ((‖e‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [centerCapTrial_apply,inner_sub_right,inner_smul_right,hi,div_mul_cancel₀ _ h,sub_self]

private theorem centerCapTrial_norm_eq_add_loss (e x : E) (he : e ≠ 0) :
    ‖x‖^2 = ‖centerCapTrial e x‖^2+‖inner ℂ e x‖^2/‖e‖^2 := by
  let a := inner ℂ e x/((‖e‖^2:ℝ):ℂ)
  let y := centerCapTrial e x
  have h0 : inner ℂ (a • e) y = 0 := by
    rw [inner_smul_left,show inner ℂ e y=0 from centerCapTrial_inner_zero he x,mul_zero]
  have hP := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • e) y h0
  have hx : a • e+y=x := by
    simp [a,y,centerCapTrial_apply]
  rw [hx,←pow_two,←pow_two,←pow_two,norm_smul] at hP
  rw [hP,add_comm]
  congr 1
  dsimp only [a]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  field_simp [(norm_pos_iff.mpr he).ne']

private theorem weighted_abs_sum_sq_le {k : ℕ} (B : Fin k → ℝ) (hB : ∀ i, 0 ≤ B i) (a : Fin k → ℂ) :
    (∑ i, ‖a i‖*B i)^2 ≤ (∑ i, B i)*(∑ i, ‖a i‖^2*B i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i => Real.sqrt (B i)) (fun i => ‖a i‖*Real.sqrt (B i))
  have hsum : (∑ i, Real.sqrt (B i)*(‖a i‖*Real.sqrt (B i))) = ∑ i, ‖a i‖*B i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show Real.sqrt (B i)*(‖a i‖*Real.sqrt (B i)) = ‖a i‖*(Real.sqrt (B i))^2 by ring,
      Real.sq_sqrt (hB i)]
  rw [hsum] at h
  simpa only [Real.sq_sqrt (hB _),mul_pow] using h

/-- In the exact norm bound of Appendix P.2, centering subtracts at
most the total cap-area fraction. The individual norm deficit and
mean bound are kept distinct in the premise and in the conclusion. -/
theorem centered_disjoint_trial_norm {k : ℕ}
    (e : E) (he : e ≠ 0) (v : Fin k → E) (B A : Fin k → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hOrt : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (hMass : ∀ i, B i-A i ≤ ‖v i‖^2)
    (hMean : ∀ i, ‖inner ℂ e (v i)‖ ≤ B i)
    (a : Fin k → ℂ) :
    (∑ i, ‖a i‖^2*(B i-A i)) -
      (∑ i, B i)/‖e‖^2*(∑ i, ‖a i‖^2*B i) ≤
      ‖centerCapTrial e (∑ i, a i • v i)‖^2 := by
  let x := ∑ i, a i • v i
  have hNorm : ‖x‖^2 = ∑ i, ‖a i‖^2*‖v i‖^2 := by
    have hs (y : E) : (inner ℂ y y).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) y
    calc
      _ = (inner ℂ x x).re := (hs x).symm
      _ = ∑ i, ‖a i‖^2*(inner ℂ (v i) (v i)).re := diagonal_inner_sum v v a hOrt
      _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ => ‖a i‖^2*z) (hs (v i)))
  have hL : ∑ i, ‖a i‖^2*(B i-A i) ≤ ‖x‖^2 := by
    rw [hNorm]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hMass i) (sq_nonneg _))
  have hMean₀ : ‖inner ℂ e x‖ ≤ ∑ i, ‖a i‖*B i := by
    dsimp only [x]
    simp only [inner_sum,inner_smul_right]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMean i) (norm_nonneg _))
  have hMeanSq : ‖inner ℂ e x‖^2 ≤ (∑ i, B i)*(∑ i, ‖a i‖^2*B i) :=
    ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (hB i))).mpr hMean₀).trans (weighted_abs_sum_sq_le B hB a)
  have hLoss : ‖inner ℂ e x‖^2/‖e‖^2 ≤ (∑ i, B i)/‖e‖^2*(∑ i, ‖a i‖^2*B i) := by
    exact (div_le_div_of_nonneg_right hMeanSq (sq_nonneg _)).trans_eq (by ring)
  have hEq := centerCapTrial_norm_eq_add_loss e x he
  change _ ≤ ‖centerCapTrial e x‖^2
  linarith only [hL,hLoss,hEq]

end Inner
end WP.V5.DenseGeometry
