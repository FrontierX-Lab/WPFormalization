import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericKleinSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCofiniteIdealEscape

/-! A genuine null support of the intrinsic origin decoration is based
at an actual retained parabolic cusp on a cofinite surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem klein_dot_coordinates (p u : ℂ) :
    (p * star u).re = p.re * u.re + p.im * u.im := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

set_option maxHeartbeats 2200000 in
-- The determinant-one rational action transports the null ray and its exact lightlike scale.
/-- Pulling a null support centered at the actual (Q)-frame pole
back to infinity gives the exact affine null support with physical scale. -/
theorem actual_null_klein_support_pullback (Q : SL(2, ℝ)) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let p := kleinAction g Complex.I
    kleinActionDenom g u * (1 - (p * star (kleinAction g u)).re) =
      originKleinDecoration Q⁻¹ * (1 - u.im) := by
  intro g p
  let a := Q 0 0
  let b := Q 0 1
  let c := Q 1 0
  let d := Q 1 1
  let S := a ^ 2 + c ^ 2
  let D := kleinActionDenom g u
  let N := kleinActionNumer g u
  have hDet := Q.det_coe
  rw [Matrix.det_fin_two] at hDet
  change a * d - b * c = 1 at hDet
  have hS : 0 < S := by
    by_contra! h
    have h₀ : a = 0 := by dsimp only [S] at h; nlinarith only [h,sq_nonneg c]
    have h₁ : c = 0 := by dsimp only [S] at h; nlinarith only [h,sq_nonneg a]
    simp [h₀,h₁] at hDet
  have hDp : 0 < D := kleinActionDenom_pos_closed g u hu
  have hp : p = originKleinPole Q⁻¹ := by
    rw [originKleinPole_eq_actual_ideal_point Q⁻¹,inv_inv]
  have hQR : Q⁻¹ 1 0 = -c := by simp [c,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hQI : Q⁻¹ 1 1 = a := by simp [a,Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hpR : p.re = 2 * a * c / S := by
    rw [hp]
    change -2 * Q⁻¹ 1 0 * Q⁻¹ 1 1 / ((Q⁻¹ 1 0) ^ 2 + (Q⁻¹ 1 1) ^ 2) = _
    rw [hQR,hQI]
    unfold S
    ring
  have hpI : p.im = (a ^ 2 - c ^ 2) / S := by
    rw [hp]
    change ((Q⁻¹ 1 1) ^ 2 - (Q⁻¹ 1 0) ^ 2) / ((Q⁻¹ 1 0) ^ 2 + (Q⁻¹ 1 1) ^ 2) = _
    rw [hQR,hQI]
    unfold S
    ring
  have hw : originKleinDecoration Q⁻¹ = 2 / S := by
    rw [originKleinDecoration,hQR,hQI]
    unfold S
    ring
  change D * (1 - (p * star (D⁻¹ • N)).re) = _
  rw [klein_dot_coordinates]
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have hLeft : D * (1 - (p.re * (D⁻¹ * N.re) + p.im * (D⁻¹ * N.im))) =
      D - (p.re * N.re + p.im * N.im) := by
    field_simp [hDp.ne']
  rw [hLeft,hpR,hpI,hw]
  have hD : D = (a ^ 2 + c ^ 2) * (1 + u.im) + 2 * (a*b + c*d) * u.re +
      (b ^ 2 + d ^ 2) * (1 - u.im) := rfl
  have hNR : N.re = 2 * a * c * (1 + u.im) + 2 * (a*d + b*c) * u.re +
      2 * b * d * (1 - u.im) := rfl
  have hNI : N.im = (a ^ 2 - c ^ 2) * (1 + u.im) + 2 * (a*b - c*d) * u.re +
      (b ^ 2 - d ^ 2) * (1 - u.im) := rfl
  rw [hD,hNR,hNI]
  field_simp [hS.ne']
  dsimp only [S]
  have hDetSq : (a*d-b*c)^2 = 1 := by rw [hDet,one_pow]
  linear_combination 2 * (1 - u.im) * hDetSq

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1500000 in
-- The exact projective scale gives both the support inequality and the active-site equality.
/-- For a physical origin site, comparison with the actual normalized
null plane depends exactly on the lower-left entry in its cusp frame. -/
theorem actual_origin_null_support_site_relation (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (a : Γ) :
    let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    let N := M * Q
    let u := originKleinPole M
    let W := originKleinBoundaryWeight Γ P
    let X := r * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I * star u).re)
    (W u ≤ X ↔ 2 ≤ (r * originKleinDecoration Q⁻¹) * (N 1 0)^2) ∧
    (W u = X ↔ 2 = (r * originKleinDecoration Q⁻¹) * (N 1 0)^2) := by
  intro M N u W X
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let v := originKleinPole N
  let D := kleinActionDenom g v
  have hv : ‖v‖ = 1 := originKleinPole_norm N
  have hDp : 0 < D := kleinActionDenom_pos_closed g v hv.le
  have hM : N * Q⁻¹ = M := mul_inv_cancel_right M Q
  have hPole : u = kleinAction g v := by
    change originKleinPole M = _
    rw [←hM,originKleinPole_precompose]
  have hDec := originKleinDecoration_precompose Q N
  rw [hM] at hDec
  have hW : D * W u = 2 * originKleinDecoration N := by
    change D * originKleinBoundaryWeight Γ P (originKleinPole M) = _
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm a]
    exact hDec
  have hD : (N 1 0)^2 + (N 1 1)^2 ≠ 0 := by
    intro hE
    have hn := originKleinDecoration_pos N
    simp [originKleinDecoration,hE] at hn
  have hHor : 1 - v.im = (N 1 0)^2 * originKleinDecoration N := by
    dsimp only [v,originKleinPole,originKleinDecoration]
    field_simp [hD]
    ring
  have hX : D * X = ((r * originKleinDecoration Q⁻¹) * (N 1 0)^2) * originKleinDecoration N := by
    dsimp only [X]
    rw [hPole,←mul_left_comm]
    change r * (kleinActionDenom g v *
      (1 - (kleinAction g Complex.I * star (kleinAction g v)).re)) = _
    rw [actual_null_klein_support_pullback Q v hv.le,hHor]
    ring
  constructor
  · rw [←mul_le_mul_iff_of_pos_left hDp,hW,hX,
      mul_le_mul_iff_of_pos_right (originKleinDecoration_pos N)]
  · constructor
    · intro hEq
      apply mul_right_cancel₀ (originKleinDecoration_pos N).ne'
      rw [←hW,←hX,hEq]
    · intro hEq
      apply mul_left_cancel₀ hDp.ne'
      rw [hW,hX,hEq]

set_option maxHeartbeats 1900000 in
-- Ordered projective pole and decoration transforms give the exact inverse-frame height bound.
/-- A genuine null affine majorant of the original physical boundary
weights imposes a uniform bound on the origin deck orbit in its ideal frame. -/
theorem actual_origin_null_majorant_bounded_orbit_height
    (P Q : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (hr : 0 < r)
    (h : ∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤
      r * (1 - ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I) * star u).re)) :
    ∀ a : Γ, (Q⁻¹ • ((a : SL(2, ℝ)) • (P • UpperHalfPlane.I))).im ≤
      r * originKleinDecoration Q⁻¹ / 2 := by
  intro a
  let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let N := M * Q
  let B := Q⁻¹ * ((a : SL(2, ℝ)) * P)
  have hMaj := h (originKleinPole M) (originKleinPole_norm M)
  have hCoeff :=
    (actual_origin_null_support_site_relation Γ P Q p hp hForm r a).1.mp hMaj
  change 2 ≤ (r * originKleinDecoration Q⁻¹) * (N 1 0)^2 at hCoeff
  have hB : B = N⁻¹ := by
    simp only [B,N,M,Subgroup.coe_inv]
    group
  have hc : B 1 0 = -(N 1 0) := by
    rw [hB,Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp
  have hBpos : 0 < (B 1 0)^2 + (B 1 1)^2 := by
    have h := originKleinDecoration_pos B
    exact ((div_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp h)
  have hC : 0 ≤ r * originKleinDecoration Q⁻¹ := (mul_pos hr (originKleinDecoration_pos _)).le
  have hc' : (N 1 0)^2 ≤ (B 1 0)^2 + (B 1 1)^2 := by
    rw [hc,neg_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hCoeff' := hCoeff.trans (mul_le_mul_of_nonneg_left hc' hC)
  have hHeight := originKleinDecoration_eq_twice_height_at_I B
  change (Q⁻¹ • ((a : SL(2, ℝ)) • (P • UpperHalfPlane.I))).im ≤ _
  rw [←mul_smul,←mul_smul,mul_assoc]
  change (B • UpperHalfPlane.I).im ≤ _
  have hH : (B • UpperHalfPlane.I).im = originKleinDecoration B / 2 := by
    rw [hHeight]
    ring
  rw [hH]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact (div_le_iff₀ hBpos).mpr hCoeff'

/-- The null ideal point of a physical origin majorant on an actual
cofinite surface is the pole of a genuine primitive parabolic. -/
theorem actual_origin_cofinite_null_majorant_pole_is_cusp
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (hr : 0 < r)
    (h : ∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤
      r * (1 - ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I) * star u).re)) :
    ∃ (g : Γ) (S : SL(2, ℝ)) (d : ℝ), g ∈ primitiveParabolics Γ ∧ d ≠ 0 ∧
      (inFrame S g = unipotent d ∨ inFrame S g = -unipotent d) ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I :=
  actual_cofinite_bounded_orbit_height_pole_is_cusp Γ hf Q (P • UpperHalfPlane.I) _
    (actual_origin_null_majorant_bounded_orbit_height Γ P Q p hp hForm r hr h)

end WP.V5.Brownian.BC
