import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.SourceFamily

/-! The closed exterior of the normalized third axis circle is preserved
by its two orthogonal reflection mirrors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.SchulzeReflection

/-- The actual side opposite the open disk of the third axis. -/
def reflectionWaistExterior (s : ℝ) : Set ℍ :=
  {z | 1 - 2 * radius s ≤ (z.re - 1)^2 + z.im^2}

theorem mirror3_real (z : ℍ) : (mirror3 • z).re = -z.re := by
  simpa [Complex.conj_re] using congrArg Complex.re (mirror3_apply z)

theorem mirror2_real_imag (z : ℍ) : (mirror2 • z).re = 2 - z.re ∧ (mirror2 • z).im = z.im := by
  have h := mirror2_apply z
  constructor
  · simpa [sub_eq_add_neg,Complex.conj_re] using congrArg Complex.re h
  · simpa using congrArg Complex.im h

theorem mirror1_real_imag (s : ℝ) (z : ℍ) :
    let R := radius s
    let D := (z.re - R)^2 + z.im^2
    (mirror1 s • z).re = R + R^2 * (z.re - R) / D ∧
      (mirror1 s • z).im = R^2 * z.im / D := by
  dsimp only
  let R := radius s
  let w := starRingEnd ℂ (z : ℂ) - (R : ℂ)
  have hr : w.re = z.re - R := by simp [w]
  have hi : w.im = -z.im := by simp [w]
  have hD : Complex.normSq w = (z.re - R)^2 + z.im^2 := by
    rw [Complex.normSq_apply,hr,hi]
    ring
  have h := mirror1_apply_radius s z
  change (((mirror1 s • z : ℍ) : ℂ)) = (R : ℂ) + (R : ℂ)^2 / w at h
  have hz₁ := congrArg Complex.re h
  have hz₂ := congrArg Complex.im h
  simp only [Complex.add_re,Complex.div_re,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,zero_div,add_zero,hr,hD] at hz₁
  simp only [Complex.add_im,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,zero_div,zero_add,hi,hD,mul_neg,neg_div,neg_neg,zero_sub] at hz₂
  exact ⟨hz₁,hz₂⟩

theorem mirror1_circle_distance_sq (s : ℝ) (z : ℍ) :
    (let R := radius s; ((mirror1 s • z).re - R)^2 + (mirror1 s • z).im^2) =
      radius s ^ 4 / ((z.re - radius s)^2 + z.im^2) := by
  let R := radius s
  let D := (z.re - R)^2 + z.im^2
  have hD : 0 < D := (sq_pos_of_pos z.im_pos).trans_le (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨hr,hi⟩ := mirror1_real_imag s z
  change ((mirror1 s • z).re - R)^2 + (mirror1 s • z).im^2 = R^4 / D
  change (mirror1 s • z).re = R + R^2 * (z.re - R) / D at hr
  change (mirror1 s • z).im = R^2 * z.im / D at hi
  rw [hr,hi,add_sub_cancel_left]
  field_simp [hD.ne']
  dsimp only [D]

theorem mirror1_mem_reflectionWaistExterior_iff (s : ℝ) (z : ℍ) :
    mirror1 s • z ∈ reflectionWaistExterior s ↔ z ∈ reflectionWaistExterior s := by
  let R := radius s
  let D := (z.re - R)^2 + z.im^2
  have hR : 0 < R := radius_pos s
  have hD : 0 < D := (sq_pos_of_pos z.im_pos).trans_le (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨hr,hi⟩ := mirror1_real_imag s z
  change
    1 - 2 * R ≤ ((mirror1 s • z).re - 1)^2 + (mirror1 s • z).im^2 ↔
    1 - 2 * R ≤ (z.re - 1)^2 + z.im^2
  have hEq :
      ((mirror1 s • z).re - 1)^2 + (mirror1 s • z).im^2 - (1 - 2 * R) =
        (R^2 / D) * ((z.re - 1)^2 + z.im^2 - (1 - 2 * R)) := by
    change (mirror1 s • z).re = R + R^2 * (z.re - R) / D at hr
    change (mirror1 s • z).im = R^2 * z.im / D at hi
    rw [hr,hi]
    field_simp [hD.ne']
    dsimp only [D]
    ring
  constructor
  · intro h
    have hNonneg := sub_nonneg.mpr h
    rw [hEq] at hNonneg
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (div_pos (sq_pos_of_pos hR) hD)).mp hNonneg)
  · intro h
    apply sub_nonneg.mp
    rw [hEq]
    exact mul_nonneg (div_nonneg (sq_nonneg R) hD.le) (sub_nonneg.mpr h)

theorem mirror2_mem_reflectionWaistExterior_iff (s : ℝ) (z : ℍ) :
    mirror2 • z ∈ reflectionWaistExterior s ↔ z ∈ reflectionWaistExterior s := by
  obtain ⟨hr,hi⟩ := mirror2_real_imag z
  change 1 - 2 * radius s ≤ ((mirror2 • z).re - 1)^2 + (mirror2 • z).im^2 ↔
    1 - 2 * radius s ≤ (z.re - 1)^2 + z.im^2
  rw [hr,hi,show 2 - z.re - 1 = -(z.re - 1) by ring,neg_sq]

theorem mem_reflectionWaistExterior_of_nonpositive_real (s : ℝ) (z : ℍ) (hz : z.re ≤ 0) :
    z ∈ reflectionWaistExterior s := by
  change 1 - 2 * radius s ≤ (z.re - 1)^2 + z.im^2
  nlinarith [radius_pos s,sq_nonneg z.re,sq_nonneg z.im]

end WP.V5.Spectral.SchulzeExact
