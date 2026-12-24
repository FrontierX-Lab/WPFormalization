import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation

open AxisClassification

/-- A literal horizontal segment at a positive height. -/
def horizontal (s y : ℝ) (hy : 0 < y) (t : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨t * s, y⟩ hy

theorem horizontal_endpoints (s y : ℝ) (hy : 0 < y) :
    horizontal s y hy 1 = unipotent s • horizontal s y hy 0 := by
  rw [unipotent_smul]
  apply UpperHalfPlane.ext_re_im <;> simp [horizontal, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]

/-- The real horizontal speed has the genuine hyperbolic bound |s|/y. -/
theorem horizontal_dist_le (s y : ℝ) (hy : 0 < y) (t u : ℝ) :
    dist (horizontal s y hy t) (horizontal s y hy u) ≤ (|s| / y) * dist t u := by
  have hc : ((horizontal s y hy t : ℍ) : ℂ) - (horizontal s y hy u : ℂ) =
      (((t - u) * s : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [horizontal]
      ring
    · simp [horizontal]
  have hd : dist ((horizontal s y hy t : ℍ) : ℂ) (horizontal s y hy u : ℂ) =
      |s| * dist t u := by
    rw [dist_eq_norm, hc, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.dist_eq, mul_comm]
  have h := UpperHalfPlane.dist_le_dist_coe_div_sqrt
    (horizontal s y hy t) (horizontal s y hy u)
  rw [hd] at h
  change dist (horizontal s y hy t) (horizontal s y hy u) ≤
    |s| * dist t u / Real.sqrt (y * y) at h
  rw [Real.sqrt_mul_self hy.le] at h
  exact h.trans_eq (by ring)

theorem horizontal_lipschitz (s y : ℝ) (hy : 0 < y) :
    LipschitzWith ⟨|s| / y, div_nonneg (abs_nonneg _) hy.le⟩ (horizontal s y hy) :=
  LipschitzWith.of_dist_le_mul (horizontal_dist_le s y hy)

/-- A concrete interpolation of arbitrary lifted points to a horizontal
segment; logarithmic height stays positive at every intermediate time. -/
def interpolate (r t s y : ℝ) (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ⟨(1 - r) * z.re + r * (t * s),
    Real.exp ((1 - r) * Real.log z.im + r * Real.log y)⟩ (Real.exp_pos _)

theorem interpolate_zero (t s y : ℝ) (z : ℍ) : interpolate 0 t s y z = z := by
  apply UpperHalfPlane.ext_re_im
  · simp [interpolate]
  · simpa [interpolate] using Real.exp_log z.im_pos

theorem interpolate_one (t s y : ℝ) (hy : 0 < y) (z : ℍ) :
    interpolate 1 t s y z = horizontal s y hy t := by
  apply UpperHalfPlane.ext_re_im
  · simp [interpolate, horizontal]
  · simpa [interpolate, horizontal] using Real.exp_log hy

theorem interpolate_unipotent_endpoints (r s y : ℝ) (z : ℍ) :
    interpolate r 1 s y (unipotent s • z) = unipotent s • interpolate r 0 s y z := by
  rw [unipotent_smul, unipotent_smul]
  apply UpperHalfPlane.ext_re_im
  · change (1 - r) * (s +ᵥ z).re + r * (1 * s) =
      (s +ᵥ interpolate r 0 s y z).re
    rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_re]
    change (1 - r) * (s + z.re) + r * (1 * s) =
      s + ((1 - r) * z.re + r * (0 * s))
    ring
  · simp [interpolate, UpperHalfPlane.vadd_im]

theorem continuous_interpolate (F : C(unitInterval, ℍ)) (s y : ℝ) :
    Continuous (fun p : unitInterval × unitInterval =>
      interpolate (p.1 : ℝ) (p.2 : ℝ) s y (F p.2)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hreal : Continuous (fun p : unitInterval × unitInterval =>
      (1 - (p.1 : ℝ)) * (F p.2).re + (p.1 : ℝ) * ((p.2 : ℝ) * s)) := by fun_prop
  have himag : Continuous (fun p : unitInterval × unitInterval =>
      Real.exp ((1 - (p.1 : ℝ)) * Real.log (F p.2).im + (p.1 : ℝ) * Real.log y)) := by
    have hlog : Continuous (fun p : unitInterval × unitInterval => Real.log (F p.2).im) :=
      (UpperHalfPlane.continuous_im.comp (F.continuous.comp continuous_snd)).log
        (fun p => (F p.2).im_ne_zero)
    exact Real.continuous_exp.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hlog).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  convert (Complex.continuous_ofReal.comp hreal).add
    ((Complex.continuous_ofReal.comp himag).mul (continuous_const : Continuous (fun _ => Complex.I))) using 1
  funext p
  apply Complex.ext <;>
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, interpolate,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, sub_zero]

/-- Genuine trace-boundary elements are conjugate in their actual action to
horizontal unipotents, including both central identity signs. -/
theorem exists_unipotent_action_of_abs_trace_eq_two (A : SL(2, ℝ))
    (hA : |Matrix.trace A.val| = 2) :
    ∃ P : SL(2, ℝ), ∃ s : ℝ, ∀ z : ℍ, A • (P • z) = P • (unipotent s • z) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hA with hp | hn
  · obtain ⟨P, s, hP⟩ := normal_form_trace_two A hp
    refine ⟨P, s, fun z => ?_⟩
    rw [hP, mul_smul, mul_smul, inv_smul_smul]
  · have hneg : Matrix.trace (-A).val = 2 := by simpa using congrArg Neg.neg hn
    obtain ⟨P, s, hP⟩ := normal_form_trace_two (-A) hneg
    refine ⟨P, s, fun z => ?_⟩
    have hh : (-A) • (P • z) = P • (unipotent s • z) := by
      rw [hP, mul_smul, mul_smul, inv_smul_smul]
    simpa only [neg_smul] using hh

/-- A concrete deformation of a lifted curve to a high horizontal segment
in the actual unipotent coordinates. -/
def deformation (P : SL(2, ℝ)) (s y : ℝ) (F : C(unitInterval, ℍ)) :
    C(unitInterval × unitInterval, ℍ) :=
  let E : C(unitInterval, ℍ) :=
    ⟨fun t => P⁻¹ • F t, (isometry_smul ℍ P⁻¹).continuous.comp F.continuous⟩
  ⟨fun p => P • interpolate (p.1 : ℝ) (p.2 : ℝ) s y (E p.2),
    (isometry_smul ℍ P).continuous.comp (continuous_interpolate E s y)⟩

theorem deformation_zero (P : SL(2, ℝ)) (s y : ℝ) (F : C(unitInterval, ℍ))
    (t : unitInterval) : deformation P s y F (0, t) = F t := by
  change P • interpolate 0 (t : ℝ) s y (P⁻¹ • F t) = _
  rw [interpolate_zero, smul_inv_smul]

theorem deformation_one (P : SL(2, ℝ)) (s y : ℝ) (hy : 0 < y)
    (F : C(unitInterval, ℍ)) (t : unitInterval) :
    deformation P s y F (1, t) = P • horizontal s y hy (t : ℝ) := by
  change P • interpolate 1 (t : ℝ) s y (P⁻¹ • F t) = _
  rw [interpolate_one _ _ _ hy]

theorem deformation_endpoints (A P : SL(2, ℝ)) (s y : ℝ)
    (hA : ∀ z : ℍ, A • (P • z) = P • (unipotent s • z))
    (F : C(unitInterval, ℍ)) (hF : F 1 = A • F 0) (r : unitInterval) :
    deformation P s y F (r, 1) = A • deformation P s y F (r, 0) := by
  have he : P⁻¹ • F 1 = unipotent s • (P⁻¹ • F 0) := by
    apply (isometry_smul ℍ P).injective
    dsimp only
    rw [smul_inv_smul, ← hA, smul_inv_smul, hF]
  change P • interpolate (r : ℝ) 1 s y (P⁻¹ • F 1) =
    A • (P • interpolate (r : ℝ) 0 s y (P⁻¹ • F 0))
  rw [he, interpolate_unipotent_endpoints, hA]

end WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation
