import Papers.WP.Proof.Analysis.Painleve.Borel.SlitPathGeometry

/-! A genuine convex strip around a nonreal line, contained in the original
Borel slit, with uniform resolvent bounds and compact convex path patches. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Complex
open WP.External.PainleveAnalytic
open scoped ComplexConjugate

/-- The strip is in the original ambient complex coordinates. -/
def borelRayStrip (u : ℂ) : Set ℂ := {z | |(z * conj u).im| < |u.im| / 2}

lemma borelRayStrip_open (u : ℂ) : IsOpen (borelRayStrip u) := by
  apply isOpen_lt _ continuous_const
  fun_prop

lemma borelRayStrip_convex (u : ℂ) : Convex ℝ (borelRayStrip u) := by
  have hl : IsLinearMap ℝ (fun z : ℂ => (z * conj u).im) := {
    map_add := by intro x y; simp only [add_mul, Complex.add_im]
    map_smul := by intro a z; simp only [smul_mul_assoc, Complex.smul_im, smul_eq_mul] }
  have he : borelRayStrip u = {z : ℂ | -(|u.im| / 2) < (z * conj u).im} ∩
      {z : ℂ | (z * conj u).im < |u.im| / 2} := by
    ext z
    exact (abs_lt : |(z * conj u).im| < |u.im| / 2 ↔
      -(|u.im| / 2) < (z * conj u).im ∧ (z * conj u).im < |u.im| / 2)
  rw [he]
  exact (convex_halfSpace_gt hl _).inter (convex_halfSpace_lt hl _)

lemma borelRayStrip_ray_mem {u : ℂ} (him : u.im ≠ 0) (t : ℝ) :
    (t : ℂ) * u ∈ borelRayStrip u := by
  have he : (((t : ℂ) * u) * conj u).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  change |(((t : ℂ) * u) * conj u).im| < |u.im| / 2
  rw [he, abs_zero]
  exact half_pos (abs_pos.mpr him)

lemma borelRayStrip_zero_mem {u : ℂ} (him : u.im ≠ 0) : (0 : ℂ) ∈ borelRayStrip u := by
  simpa using borelRayStrip_ray_mem him 0

lemma borelRayStrip_subset_borelSlit {u : ℂ} (him : u.im ≠ 0) :
    borelRayStrip u ⊆ borelSlit := by
  intro z hz
  by_cases hzi : z.im = 0
  · right
    have hh : |z.re| * |u.im| < |u.im| / 2 := by
      simpa only [borelRayStrip, mem_ofPred_eq, Complex.mul_im, Complex.conj_im,
        hzi, zero_mul, add_zero, abs_mul, abs_neg] using hz
    have hi : 0 < |u.im| := abs_pos.mpr him
    nlinarith
  · exact Or.inl hzi

/-- Both poles stay at a uniform positive distance from the strip. -/
lemma borelRayStrip_distance_bounds {u z : ℂ} (hunit : ‖u‖ = 1)
    (hz : z ∈ borelRayStrip u) :
    |u.im| / 2 ≤ ‖z - 1‖ ∧ |u.im| / 2 ≤ ‖z + 1‖ := by
  have hrot (w : ℂ) : |(w * conj u).im| ≤ ‖w‖ := by
    simpa only [norm_mul, Complex.norm_conj, hunit, mul_one] using
      Complex.abs_im_le_norm (w * conj u)
  have hminus : |u.im| ≤ ‖z - 1‖ + |(z * conj u).im| := by
    calc
      |u.im| = |((z - 1) * conj u).im - (z * conj u).im| := by
        congr 1
        simp only [sub_mul, Complex.sub_im, one_mul, Complex.conj_im]
        ring
      _ ≤ |((z - 1) * conj u).im| + |(z * conj u).im| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (((z - 1) * conj u).im) ((z * conj u).im)
      _ ≤ _ := add_le_add (hrot (z - 1)) le_rfl
  have hplus : |u.im| ≤ |(z * conj u).im| + ‖z + 1‖ := by
    calc
      |u.im| = |(z * conj u).im - ((z + 1) * conj u).im| := by
        congr 1
        simp only [add_mul, Complex.add_im, one_mul, Complex.conj_im]
        ring
      _ ≤ |(z * conj u).im| + |((z + 1) * conj u).im| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le ((z * conj u).im) (((z + 1) * conj u).im)
      _ ≤ _ := add_le_add le_rfl (hrot (z + 1))
  change |(z * conj u).im| < |u.im| / 2 at hz
  constructor <;> linarith

/-- The actual resolvent with its linear factor has a uniform bound on the
entire unbounded strip; the constant is independent of the ray parameter. -/
lemma borelRayStrip_inverse_bound {u : ℂ} (hunit : ‖u‖ = 1) (him : u.im ≠ 0)
    {z : ℂ} (hz : z ∈ borelRayStrip u) :
    ‖z‖ * ‖(z ^ 2 - 1)⁻¹‖ ≤ 2 / |u.im| := by
  have hb := borelRayStrip_distance_bounds hunit hz
  have hi : 0 < |u.im| := abs_pos.mpr him
  have hsum : 2 * ‖z‖ ≤ ‖z - 1‖ + ‖z + 1‖ := by
    have he : (z - 1) + (z + 1) = (2 : ℂ) * z := by ring
    have h := norm_add_le (z - 1) (z + 1)
    rw [he, norm_mul] at h
    norm_num at h
    exact h
  have hprod : (|u.im| / 2) * ‖z‖ ≤ ‖z - 1‖ * ‖z + 1‖ := by
    have h1 := mul_le_mul_of_nonneg_right hb.1 (norm_nonneg (z + 1))
    have h2 := mul_le_mul_of_nonneg_left hb.2 (norm_nonneg (z - 1))
    have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ |u.im| / 2)
    nlinarith
  have hnorm : ‖z ^ 2 - 1‖ = ‖z - 1‖ * ‖z + 1‖ := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
  have hden : 0 < ‖z ^ 2 - 1‖ := norm_pos_iff.mpr
    (slit_denominator_ne_zero (borelRayStrip_subset_borelSlit him hz))
  rw [norm_inv, ← div_eq_mul_inv, div_le_div_iff₀ hden hi]
  rw [hnorm]
  nlinarith

/-- A uniform bound for the inverse denominator itself, useful together with
the sharper linearly weighted bound. -/
lemma borelRayStrip_plain_inverse_bound {u : ℂ} (hunit : ‖u‖ = 1) (him : u.im ≠ 0)
    {z : ℂ} (hz : z ∈ borelRayStrip u) : ‖(z ^ 2 - 1)⁻¹‖ ≤ 4 / |u.im| ^ 2 := by
  have hb := borelRayStrip_distance_bounds hunit hz
  have hi : 0 < |u.im| := abs_pos.mpr him
  have hprod : (|u.im| / 2) * (|u.im| / 2) ≤ ‖z - 1‖ * ‖z + 1‖ :=
    mul_le_mul hb.1 hb.2 (by positivity) (norm_nonneg _)
  have hnorm : ‖z ^ 2 - 1‖ = ‖z - 1‖ * ‖z + 1‖ := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
  have hden : 0 < ‖z ^ 2 - 1‖ := norm_pos_iff.mpr
    (slit_denominator_ne_zero (borelRayStrip_subset_borelSlit him hz))
  rw [norm_inv, inv_le_iff_one_le_mul₀ hden, div_mul_eq_mul_div,
    le_div_iff₀ (sq_pos_of_pos hi), hnorm]
  nlinarith

/-- Every point on the line admits a genuine compact convex patch inside the
same fixed strip, with both the origin and that point in its interior. -/
lemma exists_compact_convex_ray_patch {u : ℂ} (him : u.im ≠ 0) (t : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ (0 : ℂ) ∈ interior K ∧
      (t : ℂ) * u ∈ interior K ∧ K ⊆ borelRayStrip u := by
  let p : ℂ := (t : ℂ) * u
  have hseg : IsCompact (segment ℝ (0 : ℂ) p) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hsub : segment ℝ (0 : ℂ) p ⊆ borelRayStrip u :=
    (borelRayStrip_convex u).segment_subset (borelRayStrip_zero_mem him)
      (borelRayStrip_ray_mem him t)
  obtain ⟨δ, hδ, hδsub⟩ := hseg.exists_cthickening_subset_open (borelRayStrip_open u) hsub
  refine ⟨cthickening δ (segment ℝ (0 : ℂ) p), hseg.cthickening,
    (convex_segment (0 : ℂ) p).cthickening δ, ?_, ?_, hδsub⟩
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (left_mem_segment ℝ _ _))
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (right_mem_segment ℝ _ _))

end WP.Analysis.PainleveBorel
