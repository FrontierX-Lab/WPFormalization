import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryMatchReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentResidual

/-! The physical noncircular jump matrices reflect with their original orientation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Set PainleveInfinityActual PainleveKapaevActual
open scoped ComplexConjugate

theorem conj_map_smul_mat2 (b : ℂ) (M : Mat2) :
    (b • M).map conj = conj b • M.map conj := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem branchRoot_conj_of_slit {u : ℂ} (hu : u ∈ slitPlane) :
    branchRoot (conj u) = conj (branchRoot u) := by
  simpa only [branchRoot, ofReal_div, ofReal_one, ofReal_ofNat] using cpow_real_reflect
    (slitPlane_arg_ne_pi hu) (1 / 2)

theorem kapaevShiftedUpperMatrix_conj {u : ℂ} (hu : u ∈ slitPlane) :
    (kapaevShiftedUpperMatrix (conj u)).map conj = kapaevShiftedUpperMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kapaevShiftedUpperMatrix, branchRoot_conj_of_slit hu]

theorem kapaevVariableSaddleMatrix_conj {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (kapaevVariableSaddleMatrix a (-q)).map conj = kapaevVariableSaddleMatrix a q := by
  let w := saddleContour a q + 2 * (a : ℂ)
  have hw : w ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    change 0 < (saddleContour a q + 2 * (a : ℂ)).re
    simp only [add_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
    linarith [saddleContour_re_lower ha q]
  have hZ : saddleContour a (-q) + 2 * (a : ℂ) = conj w := by
    rw [saddleContour_conj]
    simp only [w, map_add, map_mul, map_ofNat, conj_ofReal]
  change (kapaevShiftedUpperMatrix (saddleContour a (-q) + 2 * (a : ℂ))).map conj = _
  rw [hZ, kapaevShiftedUpperMatrix_conj hw]
  rfl

theorem kapaevShiftedUpperMatrix_sq_eq_zero {u : ℂ} (hu : u ≠ 0) :
    kapaevShiftedUpperMatrix u * kapaevShiftedUpperMatrix u = 0 := by
  let b := branchRoot u
  have hb : b ≠ 0 := branchRoot_ne_zero hu
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kapaevShiftedUpperMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    branchRoot_ne_zero hu, mul_inv_cancel₀, inv_mul_cancel₀]

theorem kapaevOriginalPositiveHalfJump_reflect {a ρ s : ℝ} (h : KapaevMixedContourScale a ρ)
    (hs : s ∈ Ioo 0 (3 - ρ)) :
    let J : Mat2 := Matrix.of (fun i j => kapaevPositiveAiryTailResidualEntry a ρ i j s)
    J.map conj = -J ∧ J * J = 0 := by
  let r := a * (ρ + s)
  let G := kapaevPositiveAiryTailHalfPhase a ρ s
  let U := kapaevShiftedUpperMatrix (r : ℂ)
  let b := I / 2 * G
  have hr : 0 < r := mul_pos h.positiveScale (add_pos h.positiveRadius hs.1)
  have hrSlit : (r : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using hr))
  have hU : U.map conj = U := by
    simpa only [conj_ofReal, U] using kapaevShiftedUpperMatrix_conj hrSlit
  have hB : conj b = -b := by
    simp only [b, G, map_mul, map_div₀, map_ofNat, conj_I, neg_div, neg_mul,
      kapaevPositiveAiryTailHalfPhase_conj h hs]
  have hM : Matrix.of (fun i j => kapaevPositiveAiryTailResidualEntry a ρ i j s) = b • U := by
    ext i j
    simp [kapaevPositiveAiryTailResidualEntry, b, G, U, r, smul_eq_mul]
    ring
  change _ at hM
  rw [hM]
  constructor
  · rw [conj_map_smul_mat2, hB, hU, neg_smul]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [kapaevShiftedUpperMatrix_sq_eq_zero (Complex.ofReal_ne_zero.mpr hr.ne'), smul_zero]

private theorem exteriorShift_mem_slit {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 < r) : kapaevExteriorDisplacement a ε r ∈ slitPlane := by
  have hD : kapaevExteriorDisplacement a ε r =
      ((a * r : ℝ) : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2 := by
    unfold kapaevExteriorDisplacement kapaevAiryScaledLeftRay
    push_cast
    ring
  have him : (kapaevExteriorDisplacement a ε r).im = a * r * (ε * Real.sqrt 3 / 2) := by
    rw [hD, Complex.im_ofReal_mul, pow_two]
    norm_num [kapaevAiryLeftHalfDirection, Complex.mul_im, Complex.mul_re] <;> ring_nf <;> simp
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  apply mem_slitPlane_iff.mpr
  right
  rw [him]
  exact mul_ne_zero (mul_pos ha hr).ne' (div_ne_zero
    (mul_ne_zero hε0 (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num))

private theorem exteriorHalfJump_zero_eq (a ε r : ℝ) :
    kapaevPhysicalExteriorHalfJump a ε r 0 (kapaevExteriorStokesResidual I) =
      let u := kapaevExteriorDisplacement a ε r
      kapaevExteriorHalfPhase a ε r •
        (branchGauge u * kapaevExteriorStokesResidual I * branchGaugeInv u) := by
  unfold kapaevPhysicalExteriorHalfJump kapaevSaddleOuterGauge kapaevSaddleOuterGaugeInv
    actualSaddleModel
  simp

theorem kapaevOriginalExteriorHalfJump_reflect {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (kapaevPhysicalExteriorHalfJump a (-1) r 0 (kapaevExteriorStokesResidual I)).map conj =
      -kapaevPhysicalExteriorHalfJump a 1 r 0 (kapaevExteriorStokesResidual I) := by
  let u := kapaevExteriorDisplacement a 1 r
  have hu := exteriorShift_mem_slit ha (by norm_num : (1 : ℝ) ^ 2 = 1) hr
  have hDisp : kapaevExteriorDisplacement a (-1) r = conj u := by
    unfold u kapaevExteriorDisplacement
    rw [kapaevAiryScaledLeftRay_conj a 1 r]
    simp only [map_add, map_mul, map_ofNat, conj_ofReal]
  have hD : (kapaevExteriorStokesResidual I).map conj = -kapaevExteriorStokesResidual I := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevExteriorStokesResidual]
  rw [exteriorHalfJump_zero_eq, exteriorHalfJump_zero_eq]
  dsimp only
  rw [hDisp, conj_map_smul_mat2, Matrix.map_mul (f := conj), Matrix.map_mul (f := conj),
    hD, branchGaugeInv_conj hu, branchGauge_conj hu, kapaevExteriorHalfPhase_conj ha hr, conj_conj]
  simp [Matrix.neg_mul, Matrix.mul_neg]

theorem kapaevOriginalExteriorHalfJump_sq_eq_zero {a ε r : ℝ}
    (ha : 0 < a) (hε : ε ^ 2 = 1) (hr : 0 < r) :
    let J := kapaevPhysicalExteriorHalfJump a ε r 0 (kapaevExteriorStokesResidual I)
    J * J = 0 := by
  let u := kapaevExteriorDisplacement a ε r
  let G := branchGauge u
  let V := branchGaugeInv u
  let D := kapaevExteriorStokesResidual I
  let c := kapaevExteriorHalfPhase a ε r
  have hInv : V * G = 1 := (branchGauge_inverse (slitPlane_ne_zero (exteriorShift_mem_slit ha hε hr))).1
  have hD : D * D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, kapaevExteriorStokesResidual, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only
  rw [exteriorHalfJump_zero_eq]
  change (c • (G * D * V)) * (c • (G * D * V)) = 0
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (G * D * V) * (G * D * V) = G * D * (V * G) * D * V := by simp only [mul_assoc]
  rw [h, hInv, mul_one, mul_assoc G D D, hD, mul_zero, zero_mul, smul_zero]

end WP.Analysis.PainleveKapaevSaddleActual
