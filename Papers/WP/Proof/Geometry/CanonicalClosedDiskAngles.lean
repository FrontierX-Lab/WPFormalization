import Papers.WP.Proof.Geometry.ClosedDiskSLTangentTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual finite-vertex angle between inverse-Klein chord derivatives, with original
Poincare scaling. The endpoints may be finite or ideal; no frame appears in the definition. -/
def canonicalKleinAngle (p : ℍ) (a b : ℂ) : ℝ :=
  angle ((1 / p.im) • closedKleinTangentMap p (a - klein p))
    ((1 / p.im) • closedKleinTangentMap p (b - klein p))

theorem canonicalKleinAngle_eq_derivatives (p : ℍ) (a b : ℂ) :
    canonicalKleinAngle p a b = angle
      ((1 / p.im) • deriv (fun t : ℝ => inverseKlein (klein p + t • (a - klein p))) 0)
      ((1 / p.im) • deriv (fun t : ℝ => inverseKlein (klein p + t • (b - klein p))) 0) := by
  rw [(hasDerivAt_closedKleinInverse_affine p _).deriv,
    (hasDerivAt_closedKleinInverse_affine p _).deriv]
  rfl

theorem canonicalKleinAngle_eq (p : ℍ) (a b : ℂ) :
    canonicalKleinAngle p a b =
      angle (closedKleinTangentMap p (a - klein p)) (closedKleinTangentMap p (b - klein p)) :=
  poincare_tangent_angle p _ _

theorem canonicalKleinAngle_swap (p : ℍ) (a b : ℂ) :
    canonicalKleinAngle p a b = canonicalKleinAngle p b a := angle_comm _ _

theorem canonicalKleinAngle_positive_scale (p : ℍ) (a b : ℂ) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) :
    canonicalKleinAngle p (klein p + r • (a - klein p)) (klein p + s • (b - klein p)) =
      canonicalKleinAngle p a b := by
  rw [canonicalKleinAngle_eq, canonicalKleinAngle_eq]
  simp only [add_sub_cancel_left, map_smul]
  rw [angle_smul_left_of_pos _ _ hr, angle_smul_right_of_pos _ _ hs]

/-- Actual SL frame invariance, proved from its real Mobius derivative and the positive
closed-disk endpoint denominator ratios, not from a conformal-angle interface. -/
theorem canonicalKleinAngle_smul (S : SL(2, ℝ)) (p : ℍ) (a b : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    canonicalKleinAngle (S • p) (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) a)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) b) = canonicalKleinAngle p a b := by
  rw [canonicalKleinAngle_eq, closedKleinTangentMap_smul_endpoint S p a ha,
    closedKleinTangentMap_smul_endpoint S p b hb,
    angle_smul_left_of_pos _ _ (div_pos
      (kleinActionDenom_pos _ _ (klein_norm_lt_one p)) (slKleinDenom_pos_closedDisk S a ha)),
    angle_smul_right_of_pos _ _ (div_pos
      (kleinActionDenom_pos _ _ (klein_norm_lt_one p)) (slKleinDenom_pos_closedDisk S b hb)),
    twoIdeal_angle_mobius_fderiv _ p, canonicalKleinAngle_eq]

/-- A common closed-disk angle convention: genuine inverse-Klein derivative angle at
finite vertices and exactly zero at ideal vertices. Intended use restricts vertices to the disk. -/
def closedDiskVertexAngle (w a b : ℂ) : ℝ :=
  if hw : ‖w‖ < 1 then canonicalKleinAngle
    (⟨inverseKlein w, inverseKlein_im_pos w hw⟩ : ℍ) a b else 0

theorem closedDiskVertexAngle_klein (p : ℍ) (a b : ℂ) :
    closedDiskVertexAngle (klein p) a b = canonicalKleinAngle p a b := by
  rw [closedDiskVertexAngle, dite_eq_left (klein_norm_lt_one p)]
  have hp : (⟨inverseKlein (klein p),
      inverseKlein_im_pos (klein p) (klein_norm_lt_one p)⟩ : ℍ) = p :=
    UpperHalfPlane.coe_injective (inverseKlein_klein p)
  rw [hp]

theorem closedDiskVertexAngle_ideal (w a b : ℂ) (hw : ‖w‖ = 1) :
    closedDiskVertexAngle w a b = 0 := by
  rw [closedDiskVertexAngle, dite_eq_right (by rw [hw]; exact lt_irrefl 1)]

theorem closedKleinTangentMap_I (p : ℍ) :
    closedKleinTangentMap p (Complex.I - klein p) =
      (kleinDenom p / (2 * p.im)) • Complex.I := by
  have hd := (kleinDenom_pos p).ne'
  have hy := p.im_pos.ne'
  apply Complex.ext <;> simp only [closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk,
    klein, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    dsimp only [kleinDenom] at * <;> field_simp <;> ring

theorem closedKlein_circle_deriv_coordinates (p : ℍ) (hp : 0 < p.re) :
    deriv (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p)) (zeroInfinityAngle p) =
      (⟨-p.im, p.re - zeroInfinityRadius p⟩ : ℂ) := by
  have hv := circleCurve_zeroInfinity_finite_vertex p hp
  have hr := congrArg Complex.re hv
  have hi := congrArg Complex.im hv
  rw [(hasDerivAt_circleCurve _ _ _).deriv]
  apply Complex.ext <;>
    simp only [circleTangent, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · rw [mul_neg]
    exact congrArg Neg.neg hi
  · change zeroInfinityRadius p + zeroInfinityRadius p * Real.cos (zeroInfinityAngle p) = p.re at hr
    linarith

theorem closedKleinTangentMap_neg_I (p : ℍ) (hp : 0 < p.re) :
    closedKleinTangentMap p (-Complex.I - klein p) =
      (p.re * kleinDenom p / p.im) •
        deriv (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p))
          (zeroInfinityAngle p) := by
  rw [closedKlein_circle_deriv_coordinates p hp]
  have hd := (kleinDenom_pos p).ne'
  have hy := p.im_pos.ne'
  have hx := hp.ne'
  apply Complex.ext <;> simp only [closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk,
    klein, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    dsimp only [kleinDenom, zeroInfinityRadius] at * <;> field_simp <;> ring

theorem canonicalKleinAngle_zeroInfinity (p : ℍ) (hp : 0 < p.re) :
    canonicalKleinAngle p (-Complex.I) Complex.I = zeroInfinityInteriorAngle p := by
  rw [canonicalKleinAngle_eq, closedKleinTangentMap_neg_I p hp, closedKleinTangentMap_I,
    angle_smul_left_of_pos _ _ (div_pos (mul_pos hp (kleinDenom_pos p)) p.im_pos),
    angle_smul_right_of_pos _ _ (div_pos (kleinDenom_pos p) (mul_pos (by norm_num) p.im_pos)),
    angle_comm, zeroInfinityInteriorAngle, poincare_tangent_angle]

/-- The already proved SL-image angle is literally the same canonical original finite
angle of the actual transported endpoint directions. This identifies the two real curves. -/
theorem slTwoIdealInteriorAngle_eq_canonical (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    slTwoIdealInteriorAngle S p = canonicalKleinAngle (S • p)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I) := by
  rw [canonicalKleinAngle_smul S p _ _ (by simp) (by simp),
    canonicalKleinAngle_zeroInfinity p hp]
  exact slTwoIdealInteriorAngle_eq S p hp

end WP.Geometry.HyperbolicGaussBonnet
