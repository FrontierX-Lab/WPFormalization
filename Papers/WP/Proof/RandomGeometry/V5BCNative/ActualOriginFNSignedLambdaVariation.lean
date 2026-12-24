import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistStripAlgebra
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspLambda

/-! The derivative of a marked physical lambda on an actual cuff twist is
the sum of the original infinitesimal contributions from every traversed
lift of that cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "SL₂" => SL(2, ℝ)

private def signedShift (e : SL₂ × ℝ) (t : ℝ) : SL₂ :=
  e.1 * diagonal (e.2*t) * e.1⁻¹

private def signedGenerator (e : SL₂ × ℝ) : M₂ :=
  e.1.val * Matrix.diagonal ![e.2/2,-e.2/2] * (e.1⁻¹).val

private theorem signedShift_zero (e : SL₂ × ℝ) : signedShift e 0 = 1 := by
  have h : diagonal 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal_val]
  simp only [signedShift,mul_zero,h,mul_one,mul_inv_cancel]

private def lowerRowMinor (M N : M₂) : ℝ :=
  M 1 0*N 1 1-M 1 1*N 1 0

/-- The term attached to a literal oriented wall in the physical cut
path is the normalized minor of its conjugated axial insertion. -/
def actualOriginCuffLambdaInsertion (M N : SL₂) (e : SL₂ × ℝ) : ℝ :=
  lowerRowMinor (M.val*signedGenerator e) N.val / lowerRowMinor M.val N.val

private theorem lowerRowMinor_frame (A B : M₂) (Q : SL₂) :
    lowerRowMinor (A*Q.val) (B*Q.val) = lowerRowMinor A B := by
  have h := Q.det_coe
  rw [Matrix.det_fin_two] at h
  unfold lowerRowMinor
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ = (A 1 0 * B 1 1 - A 1 1 * B 1 0) *
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by ring
    _ = _ := by rw [h,mul_one]

/-- The literal derivative from one signed original lifted cuff reads its
physical axis-crossing coefficient in that cuff's own actual frame. -/
theorem actual_origin_fn_cuff_lambda_insertion_axis_readout
    (M N Q : SL₂) (s x y : ℝ) (hxy : x ≠ y)
    (hM : (M * Q) 1 0 ≠ 0) (hN : (N * Q) 1 0 ≠ 0)
    (hX : (M * Q) 1 1 = -x * (M * Q) 1 0) (hY : (N * Q) 1 1 = -y * (N * Q) 1 0) :
    actualOriginCuffLambdaInsertion M N (Q,s) = -s * actualOriginCrossingTwistRate x y := by
  let E := Matrix.diagonal (![s/2,-s/2] : Fin 2 → ℝ)
  have hP : (M.val*signedGenerator (Q,s))*Q.val = (M * Q).val*E := by
    change (M.val*(Q.val*E*(Q⁻¹).val))*Q.val = (M * Q).val*E
    rw [Matrix.mul_assoc,Matrix.mul_assoc Q.val,Matrix.mul_assoc,Matrix.mul_assoc E]
    rw [←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one]
    simp only [Matrix.mul_one,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_assoc]
  unfold actualOriginCuffLambdaInsertion
  rw [←lowerRowMinor_frame (M.val*signedGenerator (Q,s)) N.val Q,
    ←lowerRowMinor_frame M.val N.val Q,hP]
  change lowerRowMinor ((M * Q).val*E) (N * Q).val / lowerRowMinor (M * Q).val (N * Q).val = _
  unfold lowerRowMinor actualOriginCrossingTwistRate
  simp only [Matrix.mul_diagonal,Matrix.cons_val_zero,Matrix.cons_val_one,E,hX,hY]
  have hxy' : -y+x ≠ 0 := by intro h; apply hxy; linarith
  field_simp [hM,hN,sub_ne_zero.mpr hxy,hxy']
  ring

private theorem signedInsertionSum (M N : SL₂) (L : List (SL₂ × ℝ)) :
    lowerRowMinor (M.val*(L.map signedGenerator).sum) N.val / lowerRowMinor M.val N.val =
      (L.map (actualOriginCuffLambdaInsertion M N)).sum := by
  induction L with
  | nil => simp [lowerRowMinor]
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Matrix.mul_add,←ih]
    unfold actualOriginCuffLambdaInsertion lowerRowMinor
    simp only [Matrix.add_apply]
    rw [←add_div]
    congr 1
    ring

/-- An ideal arc with the exact physical signed product readout has a
log-lambda derivative equal to the sum over every wall in that product. -/
theorem actual_origin_fn_log_lambda_derivative_eq_insertion_sum
    (M N : SL₂) (L : List (SL₂ × ℝ)) (M' N' : ℝ → SL₂)
    (hMinor : M 1 0 * N 1 1 - M 1 1 * N 1 0 ≠ 0)
    (hRead : ∀ t, actualOriginPhysicalLambda (M' t) (N' t) =
      actualOriginPhysicalLambda
        (M * (L.map fun (s : SL₂ × ℝ) => s.1 * diagonal (s.2 * t) * s.1⁻¹).prod) N) :
    HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (M' t) (N' t)))
      (L.map (actualOriginCuffLambdaInsertion M N)).sum 0 := by
  let W (t : ℝ) := (L.map fun s => signedShift s t).prod
  let A := (L.map signedGenerator).sum
  let l := L.map fun s => (signedShift s,signedGenerator s)
  have hL : ∀ p ∈ l, p.1 0 = 1 ∧ ActualOriginSLVariation p.1 p.2 := by
    intro p hp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨signedShift_zero s,actual_origin_conjugated_cuff_insertion_variation s.1 s.2⟩
  have hW₀ : W 0 = 1 := by
    simpa only [W,l,List.map_map,Function.comp_def] using
      (actual_origin_sl_variation_prod_add l hL).1
  have hW : ActualOriginSLVariation W A := by
    simpa only [W,A,l,List.map_map,Function.comp_def] using
      (actual_origin_sl_variation_prod_add l hL).2
  have hConst (P : SL₂) : ActualOriginSLVariation (fun _ => P) (0 : M₂) :=
    fun i j => hasDerivAt_const (0 : ℝ) (P i j)
  have hLeft : ActualOriginSLVariation (fun t => M*W t) (M.val*A) := by
    simpa only [Matrix.zero_mul,zero_add] using
      actual_origin_sl_variation_mul (fun _ => M) W (0 : M₂) A (hConst M) hW
  have hZ : (fun t => M*W t) 0 = M := by simp only [hW₀,mul_one]
  have h := actual_origin_log_lambda_variation_of_cusp_rows (fun t => M*W t) (fun _ => N)
    (M.val*A) (0 : M₂) hLeft (hConst N) (by simpa only [hZ] using hMinor)
  simp only [hZ,Matrix.zero_apply,mul_zero,add_zero] at h
  have hEq : (fun t => Real.log (actualOriginPhysicalLambda (M' t) (N' t))) =
      (fun t => Real.log (actualOriginPhysicalLambda (M*W t) N)) :=
    funext fun t => congrArg Real.log (hRead t)
  rw [hEq,←signedInsertionSum]
  exact h

end WP.V5.Brownian.BC
