import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Endpoint angular coordinates of the true root development circles.
The Möbius denominator cocycle controls their changes of frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The horizontal center of the actual circle for an SL candidate. -/
def redArcPhysicalCenter (A : SL(2,ℝ)) : ℝ := -(A 1 1/A 1 0)

/-- Increasing angular coordinate along the upper physical half-circle. -/
def redArcEndpointAngle (c : ℝ) (z : ℍ) : ℝ :=
  Real.arctan ((z.re-c)/z.im)

theorem redArcEndpointAngle_lt_of_center_lt (z : ℍ) {c d : ℝ} (h : c < d) :
    redArcEndpointAngle d z < redArcEndpointAngle c z :=
  Real.arctan_strictMono (div_lt_div_of_pos_right (sub_lt_sub_left h z.re) z.im_pos)

/-- Changing the two root periods translates the physical circle center
only by the shift of the source root coordinate. -/
theorem redArcPhysicalCenter_comp_horizontal_periods (A : SL(2,ℝ))
    (s t : ℝ) (hA : A 1 0 ≠ 0) :
    redArcPhysicalCenter (unipotent t*A*unipotent (-s)) = redArcPhysicalCenter A+s := by
  let B := unipotent t*A*unipotent (-s)
  have hC : B 1 0 = A 1 0 := by
    dsimp only [B]
    simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,unipotent]
  have hD : B 1 1 = A 1 1-A 1 0*s := by
    dsimp only [B]
    simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,unipotent]
    ring
  change -(B 1 1/B 1 0) = -(A 1 1/A 1 0)+s
  rw [hC,hD]
  field_simp [hA]
  ring

/-- Replacing a root SL matrix by the other lift preserves its circle. -/
theorem redArcPhysicalCenter_neg (A : SL(2,ℝ)) :
    redArcPhysicalCenter (-A) = redArcPhysicalCenter A := by
  change -((-A 1 1)/(-A 1 0)) = -(A 1 1/A 1 0)
  rw [neg_div_neg_eq]

/-- Translating the point and the same circle by the common root period
preserves the angular coordinate used in its strip measure. -/
theorem redArcEndpointAngle_horizontal_translate (c s : ℝ) (z : ℍ) :
    redArcEndpointAngle (c+s) (s +ᵥ z) = redArcEndpointAngle c z := by
  unfold redArcEndpointAngle
  rw [UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re]
  rw [show s+z.re-(c+s) = z.re-c by ring]

private theorem redArcEndpointAngle_mem (c : ℝ) (z : ℍ) :
    redArcEndpointAngle c z ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
  Real.arctan_mem_Ioo _

private def arcDenom (A : SL(2,ℝ)) (z : ℍ) : ℂ :=
  UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ A) z

private theorem arcDenom_mul (A B : SL(2,ℝ)) (z : ℍ) :
    arcDenom (A*B) z = arcDenom A (B • z)*arcDenom B z := by
  have hDet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ B).det.val := by
    change 0 < B.val.det
    rw [B.property]
    exact zero_lt_one
  unfold arcDenom
  rw [map_mul,UpperHalfPlane.denom_cocycle_σ,UpperHalfPlane.σ,ite_eq_left hDet]
  rfl

private theorem arcDenom_one (z : ℍ) : arcDenom 1 z = 1 := by
  simp [arcDenom,UpperHalfPlane.denom_one]

private theorem arcDenom_normSq_eq_one (A : SL(2,ℝ)) (z : ℍ) (h : (A • z).im = z.im) :
    Complex.normSq (arcDenom A z) = 1 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hD : G.det.val = 1 := A.det_coe
  change (G • z).im = z.im at h
  rw [UpperHalfPlane.im_smul_eq_div_normSq,hD,abs_one,one_mul] at h
  have hPos : 0 < Complex.normSq (UpperHalfPlane.denom G z) :=
    UpperHalfPlane.normSq_denom_pos G z.im_ne_zero
  have he := (div_eq_iff hPos.ne').mp h
  change z.im = z.im*Complex.normSq (arcDenom A z) at he
  exact mul_left_cancel₀ z.im_pos.ne' (by simpa only [mul_one] using he.symm)

private theorem redAngle_phase (A : SL(2,ℝ)) (z : ℍ)
    (hC : A 1 0 ≠ 0) (hH : (A • z).im = z.im) :
    Complex.exp ((2*redArcEndpointAngle (redArcPhysicalCenter A) z:ℝ)*Complex.I) =
      -(star (arcDenom A z))^2 := by
  let c := A 1 0
  let d := A 1 1
  let u := (z.re+d/c)/z.im
  let η := Real.sqrt (1+u^2)
  let a := redArcEndpointAngle (redArcPhysicalCenter A) z
  let E := Complex.exp ((a:ℂ)*Complex.I)
  let D := arcDenom A z
  let κ := c*z.im*η
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hEta : η^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have hA : a = Real.arctan u := by simp [a,redArcEndpointAngle,redArcPhysicalCenter,u,c,d]
  have hD₀ : D.re = c*z.re+d := by
    change (((c:ℂ)*(z:ℂ)+(d:ℂ)):ℂ).re = _
    simp [Complex.mul_re]
  have hD₁ : D.im = c*z.im := by
    change (((c:ℂ)*(z:ℂ)+(d:ℂ)):ℂ).im = _
    simp [Complex.mul_im]
  have hRe : c*z.im*u = D.re := by
    rw [hD₀]
    dsimp only [u]
    have hc : c ≠ 0 := hC
    field_simp [hc,z.im_pos.ne']
  have hSq : κ^2 = 1 := by
    have he : D.re * D.re + D.im * D.im = 1 := by
      simpa only [Complex.normSq_apply] using (arcDenom_normSq_eq_one A z hH)
    rw [←hRe,hD₁] at he
    dsimp only [κ]
    rw [mul_pow,hEta]
    linear_combination he
  have hExp : E = (η⁻¹:ℝ)+((u/η:ℝ):ℂ)*Complex.I := by
    dsimp only [E]
    rw [hA,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
      Real.cos_arctan,Real.sin_arctan,one_div]
  have hScaled : ((κ:ℝ):ℂ)*E = Complex.I*star D := by
    rw [hExp]
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
      rw [hD₁]
      dsimp only [κ]
      field_simp [hη.ne']
      ring
    · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
      rw [←hRe]
      dsimp only [κ]
      field_simp [hη.ne']
      ring
  have hE : Complex.exp ((2*a:ℝ)*Complex.I) = E^2 := by
    change Complex.exp ((2*a:ℝ)*Complex.I) = (Complex.exp ((a:ℂ)*Complex.I))^2
    rw [pow_two,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hSqExp := congrArg (fun w : ℂ => w^2) hScaled
  change (((κ:ℝ):ℂ)*E)^2 = (Complex.I*star D)^2 at hSqExp
  rw [mul_pow,mul_pow,←Complex.ofReal_pow,hSq,Complex.ofReal_one,one_mul,
    Complex.I_sq,neg_one_mul] at hSqExp
  exact hE.trans hSqExp

private theorem real_phase_eq_mod_period {s u : ℝ}
    (h : Complex.exp ((s:ℂ)*Complex.I) = Complex.exp ((u:ℂ)*Complex.I)) :
    ∃ n : ℤ, s = u + (n:ℝ)*(2*Real.pi) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n,?_⟩
  have he := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at he
  exact he

private theorem redArc_inverse_lower_ne {A : SL(2,ℝ)} (h : A 1 0 ≠ 0) : A⁻¹ 1 0 ≠ 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  exact neg_ne_zero.mpr h

/-- The two actual root lifts of a tied finite point carry opposite
angular coordinates on the same physical red arc. -/
theorem redArcEndpointAngle_inverse (A : SL(2,ℝ)) (z : ℍ)
    (hC : A 1 0 ≠ 0) (hH : (A • z).im = z.im) :
    redArcEndpointAngle (redArcPhysicalCenter A⁻¹) (A • z) =
      -redArcEndpointAngle (redArcPhysicalCenter A) z := by
  let s := redArcEndpointAngle (redArcPhysicalCenter A) z
  let t := redArcEndpointAngle (redArcPhysicalCenter A⁻¹) (A • z)
  have hB : (A⁻¹ • (A • z)).im = (A • z).im := by rw [inv_smul_smul,hH]
  have hA := redAngle_phase A z hC hH
  have hB' := redAngle_phase A⁻¹ (A • z) (redArc_inverse_lower_ne hC) hB
  have hOne : arcDenom A⁻¹ (A • z)*arcDenom A z = 1 := by
    rw [←arcDenom_mul,inv_mul_cancel,arcDenom_one]
  have he : Complex.exp ((2*(s+t):ℝ)*Complex.I) = Complex.exp ((0:ℂ)*Complex.I) := by
    rw [zero_mul,Complex.exp_zero]
    have hSum : (((2*(s+t):ℝ):ℂ)*Complex.I) =
        (((2*t:ℝ):ℂ)*Complex.I)+(((2*s:ℝ):ℂ)*Complex.I) := by push_cast; ring
    rw [hSum,Complex.exp_add,hA,hB']
    calc
      _ = (star (arcDenom A⁻¹ (A • z)*arcDenom A z))^2 := by
        rw [star_mul,mul_pow]
        ring
      _ = 1 := by rw [hOne,star_one,one_pow]
  obtain ⟨n,hn⟩ := real_phase_eq_mod_period he
  have hs := redArcEndpointAngle_mem (redArcPhysicalCenter A) z
  have ht := redArcEndpointAngle_mem (redArcPhysicalCenter A⁻¹) (A • z)
  have hN₁ : 0 ≤ n := by
    by_contra! hh
    have hc : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hc' := mul_le_mul_of_nonneg_right hc Real.pi_pos.le
    linarith only [hn,hs.1,ht.1,hc']
  have hN₂ : n ≤ 0 := by
    by_contra! hh
    have hc : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hc' := mul_le_mul_of_nonneg_right hc Real.pi_pos.le
    linarith only [hn,hs.2,ht.2,hc']
  have hN : n = 0 := le_antisymm hN₂ hN₁
  rw [hN,Int.cast_zero,zero_mul,add_zero] at hn
  change t = -s
  linarith only [hn]

/-- Around three true mutually compatible finite root lifts, the cyclic
sum of the oriented arc coordinates is `π/2` when the resulting turn
is positive. This is the denominator-cocycle identity for the three lifts. -/
theorem redArcEndpointAngle_three_cycle (A B C : SL(2,ℝ)) (z : ℍ)
    (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0) (hC : C 1 0 ≠ 0)
    (hABC : C*(B*A) = 1)
    (htA : (A • z).im = z.im) (htB : (B • (A • z)).im = (A • z).im)
    (htC : (C • (B • (A • z))).im = (B • (A • z)).im) :
    let s := redArcEndpointAngle (redArcPhysicalCenter A) z
    let t := redArcEndpointAngle (redArcPhysicalCenter B) (A • z)
    let u := redArcEndpointAngle (redArcPhysicalCenter C) (B • (A • z))
    0 < s+t+u → s+t+u = Real.pi/2 := by
  intro s t u hPos
  have hOne : arcDenom C (B • (A • z))*arcDenom B (A • z)*arcDenom A z = 1 := by
    have h := arcDenom_mul C (B*A) z
    rw [hABC,arcDenom_one,mul_smul,arcDenom_mul] at h
    rw [mul_assoc]
    exact h.symm
  have hs := redAngle_phase A z hA htA
  have ht := redAngle_phase B (A • z) hB htB
  have hu := redAngle_phase C (B • (A • z)) hC htC
  have he : Complex.exp ((2*(s+t+u):ℝ)*Complex.I) =
      Complex.exp ((Real.pi:ℝ)*Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    have hSum : (((2*(s+t+u):ℝ):ℂ)*Complex.I) =
        (((2*u:ℝ):ℂ)*Complex.I)+(((2*t:ℝ):ℂ)*Complex.I)+(((2*s:ℝ):ℂ)*Complex.I) := by push_cast; ring
    rw [hSum,Complex.exp_add,Complex.exp_add,hs,ht,hu]
    calc
      _ = -(star (arcDenom C (B • (A • z))*arcDenom B (A • z)*arcDenom A z))^2 := by
        rw [star_mul,star_mul,mul_pow,mul_pow]
        ring
      _ = -1 := by rw [hOne,star_one,one_pow]
  obtain ⟨n,hn⟩ := real_phase_eq_mod_period he
  have has := redArcEndpointAngle_mem (redArcPhysicalCenter A) z
  have hat := redArcEndpointAngle_mem (redArcPhysicalCenter B) (A • z)
  have hau := redArcEndpointAngle_mem (redArcPhysicalCenter C) (B • (A • z))
  have hN₁ : 0 ≤ n := by
    by_contra! hh
    have hc : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hc' := mul_le_mul_of_nonneg_right hc Real.pi_pos.le
    linarith only [hn,hPos,hc',Real.pi_pos]
  have hN₂ : n ≤ 0 := by
    by_contra! hh
    have hc : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hc' := mul_le_mul_of_nonneg_right hc Real.pi_pos.le
    linarith only [hn,has.2,hat.2,hau.2,hc']
  have hN : n = 0 := le_antisymm hN₂ hN₁
  rw [hN,Int.cast_zero,zero_mul,add_zero] at hn
  linarith only [hn]

end WP.V5.Brownian.BC
