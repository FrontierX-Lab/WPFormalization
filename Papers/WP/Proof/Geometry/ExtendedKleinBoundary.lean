import Papers.WP.Proof.Geometry.FiniteDirichletRegion

noncomputable section
open scoped UpperHalfPlane
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- The original Klein rational formula extended continuously to the real
boundary. The ambient space is the Euclidean complex plane throughout. -/
def extendedKlein (z : ℂ) : ℂ :=
  ⟨2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1),
    (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)⟩

theorem extendedKlein_coe (z : ℍ) : extendedKlein (z : ℂ) = klein z := rfl

theorem continuous_extendedKlein : Continuous extendedKlein := by
  have hd : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by intro z; positivity
  have hc : Continuous (fun z : ℂ =>
      (((2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1) : ℝ) : ℂ)) +
      (((z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1) : ℝ) : ℂ) * Complex.I) := by
    fun_prop (disch := exact hd _)
  convert hc using 1
  funext z
  exact (Complex.re_add_im (extendedKlein z)).symm

theorem extendedKlein_real_norm (x : ℝ) : ‖extendedKlein (x : ℂ)‖ = 1 := by
  have hd : x ^ 2 + 1 ≠ 0 := by positivity
  have hs : Complex.normSq (extendedKlein (x : ℂ)) = 1 := by
    simp only [extendedKlein, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    field_simp
    ring
  have hn := norm_nonneg (extendedKlein (x : ℂ))
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith

theorem extendedKlein_real_dist_I_sq (x : ℝ) :
    dist (extendedKlein (x : ℂ)) Complex.I ^ 2 = 4 / (x ^ 2 + 1) := by
  have hd : x ^ 2 + 1 ≠ 0 := by positivity
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp only [extendedKlein, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, sub_zero]
  field_simp
  ring

theorem exists_real_boundary_near_I (r : ℝ) (hr : 0 < r) :
    ∃ x : ℝ, extendedKlein (x : ℂ) ∈ ball Complex.I r := by
  refine ⟨4 / r, ?_⟩
  change dist (extendedKlein ((4 / r : ℝ) : ℂ)) Complex.I < r
  apply (sq_lt_sq₀ dist_nonneg hr.le).mp
  rw [extendedKlein_real_dist_I_sq]
  apply (div_lt_iff₀ (by positivity : 0 < (4 / r) ^ 2 + 1)).mpr
  have he : r ^ 2 * ((4 / r) ^ 2 + 1) = 16 + r ^ 2 := by
    field_simp
    ring
  rw [he]
  nlinarith [sq_pos_of_pos hr]

theorem real_boundary_preimage (w : ℂ) (hw : ‖w‖ = 1) (hne : w ≠ Complex.I) :
    extendedKlein ((w.re / (1 - w.im) : ℝ) : ℂ) = w := by
  have hs : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have him : w.im ≠ 1 := by
    intro hi
    have hre : w.re = 0 := by rw [hi] at hs; nlinarith [sq_nonneg w.re]
    exact hne (Complex.ext (by simpa only [Complex.I_re] using hre)
      (by simpa only [Complex.I_im] using hi))
  have hd : 1 - w.im ≠ 0 := sub_ne_zero.mpr (Ne.symm him)
  have hD : (w.re / (1 - w.im)) ^ 2 + 1 = 2 / (1 - w.im) := by
    field_simp
    nlinarith [hs]
  apply Complex.ext
  · simp only [extendedKlein, Complex.ofReal_re, Complex.ofReal_im]
    norm_num only [zero_pow, add_zero]
    rw [hD]
    field_simp
  · simp only [extendedKlein, Complex.ofReal_re, Complex.ofReal_im]
    norm_num only [zero_pow, add_zero]
    have hnum : (w.re / (1 - w.im)) ^ 2 - 1 = 2 * w.im / (1 - w.im) := by
      have h := hD
      field_simp at h ⊢
      nlinarith
    rw [hnum, hD]
    field_simp

/-- Every open neighbourhood of an ideal circle point contains the image
of a genuine finite real boundary point, including near the point at infinity. -/
theorem exists_real_boundary_in_open (U : Set ℂ) (hU : IsOpen U) (w : ℂ)
    (hwU : w ∈ U) (hw : ‖w‖ = 1) : ∃ x : ℝ, extendedKlein (x : ℂ) ∈ U := by
  by_cases he : w = Complex.I
  · subst w
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU Complex.I hwU
    obtain ⟨x, hx⟩ := exists_real_boundary_near_I r hr
    exact ⟨x, hball hx⟩
  · refine ⟨w.re / (1 - w.im), ?_⟩
    rw [real_boundary_preimage w hw he]
    exact hwU

end WP.Geometry.HyperbolicDirichlet
