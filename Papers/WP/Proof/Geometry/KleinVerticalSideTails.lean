import Papers.WP.Proof.Geometry.ActualTruncatedFrontier

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.RetainedSides

/-- The original affine vertical-support form really preserves barycentric combinations. -/
theorem kleinVerticalForm_combo (x : ℝ) (a b : ℂ) (s t : ℝ) (hst : s + t = 1) :
    kleinVerticalForm x (s • a + t • b) =
      s * kleinVerticalForm x a + t * kleinVerticalForm x b := by
  unfold kleinVerticalForm
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination x * hst

/-- On a genuine vertical hyperbolic geodesic, height has the same strict order as
its original Klein imaginary coordinate. -/
theorem klein_im_le_iff_of_re_eq (c z : ℍ) (hre : c.re = z.re) :
    (klein c).im ≤ (klein z).im ↔ c.im ≤ z.im := by
  change (c.re^2+c.im^2-1)/kleinDenom c ≤ (z.re^2+z.im^2-1)/kleinDenom z ↔ _
  rw [div_le_div_iff₀ (kleinDenom_pos c) (kleinDenom_pos z)]
  dsimp only [kleinDenom]
  rw [hre]
  constructor <;> intro h <;> nlinarith [c.im_pos, z.im_pos]

/-- Exact ORIGINAL vertical geodesic tail, including its finite cut endpoint and
retaining the ideal pole only in the Euclidean segment, not as an upper-half-plane point. -/
theorem klein_vertical_tail_iff (c z : ℍ) :
    klein z ∈ segment ℝ (klein c) Complex.I ↔ z.re = c.re ∧ c.im ≤ z.im := by
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, hab, he⟩ := hz
    have hform : kleinVerticalForm c.re (klein z) = 0 := by
      rw [← he, kleinVerticalForm_combo _ _ _ _ _ hab,
        (kleinVerticalForm_zero_iff c.re c).mpr rfl]
      simp [kleinVerticalForm]
    have hre := (kleinVerticalForm_zero_iff c.re z).mp hform
    refine ⟨hre, (klein_im_le_iff_of_re_eq c z hre.symm).mp ?_⟩
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul] at hi
    have hc : (klein c).im < 1 := (Complex.im_le_norm _).trans_lt (klein_norm_lt_one c)
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hc.le)]
  · rintro ⟨hre, hle⟩
    let t := (z.im^2-c.im^2)/kleinDenom z
    have hs : 0 ≤ z.im^2-c.im^2 := by nlinarith [c.im_pos]
    have ht0 : 0 ≤ t := div_nonneg hs (kleinDenom_pos z).le
    have ht1 : t ≤ 1 := by
      apply (div_le_one (kleinDenom_pos z)).mpr
      dsimp only [kleinDenom]
      nlinarith [sq_nonneg z.re, sq_nonneg c.im]
    refine ⟨1-t, t, by linarith, ht0, by ring, ?_⟩
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
    all_goals
      dsimp only [klein, t]
      rw [hre]
      field_simp [ne_of_gt (kleinDenom_pos z), ne_of_gt (kleinDenom_pos c)]
      dsimp only [kleinDenom]
      rw [hre]
      ring

/-- Original closed-disk segment transport gives an exact membership equivalence. -/
theorem kleinAction_mem_segment_iff (g : GL (Fin 2) ℝ) (a b w : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    kleinAction g w ∈ segment ℝ (kleinAction g a) (kleinAction g b) ↔
      w ∈ segment ℝ a b := by
  rw [← kleinAction_image_segment_closed g a b ha hb]
  constructor
  · rintro ⟨v, hv, he⟩
    have hvn : ‖v‖ ≤ 1 := by
      have hh := (convex_closedBall (0 : ℂ) 1).segment_subset
        (by simpa using ha) (by simpa using hb) hv
      simpa using hh
    have heq := kleinAction_injOn_closedDisk g (by simpa using hvn) (by simpa using hw) he
    exact heq ▸ hv
  · exact fun h => ⟨w, h, rfl⟩

/-- Exact tail criterion after the genuine SL cusp frame, with its actual real and
imaginary coordinates. No projective toy model or auxiliary hyperbolic carrier is used. -/
theorem framed_vertical_tail_iff (P : SL(2, ℝ)) (c z : ℍ) :
    klein z ∈ segment ℝ (klein c)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ↔
      (P⁻¹ • z).re = (P⁻¹ • c).re ∧ (P⁻¹ • c).im ≤ (P⁻¹ • z).im := by
  have hh := kleinAction_mem_segment_iff (Matrix.SpecialLinearGroup.mapGL ℝ P)
    (klein (P⁻¹ • c)) Complex.I (klein (P⁻¹ • z))
    (klein_norm_lt_one _).le (by simp) (klein_norm_lt_one _).le
  rw [kleinAction_klein, kleinAction_klein] at hh
  change klein (P • (P⁻¹ • z)) ∈ segment ℝ (klein (P • (P⁻¹ • c))) _ ↔ _ at hh
  simpa only [smul_inv_smul, klein_vertical_tail_iff] using hh

/-- The actual pole belongs to the closure of every genuine positive-height cap. -/
theorem pole_mem_actualClosedCuspCap (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∈ actualClosedCuspCap P Y := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨H, hH, hs⟩ := exists_height_closed_cap_subset P ε hε
  let K := max Y H + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_left Y H]
  let z := framedHorocyclePoint P K hK 0
  have hzK : klein z ∈ actualClosedCuspCap P K := subset_closure ⟨z, by simp [z], rfl⟩
  have hnear := hs K (by dsimp [K]; linarith [le_max_right Y H]) hzK
  refine ⟨klein z, ⟨z, ?_, rfl⟩, ?_⟩
  · change Y ≤ (P⁻¹ • framedHorocyclePoint P K hK 0).im
    rw [framedHorocyclePoint_im]
    dsimp [K]
    linarith [le_max_left Y H]
  · simpa [dist_comm] using mem_ball.mp hnear

/-- The entire genuine closed geodesic tail is inside its actual closed cap. -/
theorem framed_closed_tail_subset_cap (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (c : ℍ) (hc : (P⁻¹ • c).im = Y) :
    segment ℝ (klein c) (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ⊆
      actualClosedCuspCap P Y := by
  intro w hw
  let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I
  have hvn : ‖v‖ = 1 := norm_kleinAction_of_norm_one _ _
    (kleinActionDenom_pos_closed _ _ (by simp)).ne' (by simp)
  by_cases he : w = v
  · rw [he]
    exact pole_mem_actualClosedCuspCap P Y hY
  have hwn : ‖w‖ < 1 := by
    rw [← insert_endpoints_openSegment] at hw
    rcases hw with rfl | hh | hh
    · exact klein_norm_lt_one c
    · exact (he hh).elim
    · have hn := openSegment_subset_ball_of_ne (z := (0 : ℂ)) (r := (1 : ℝ))
        (by simpa using (klein_norm_lt_one c).le)
        (by simpa using hvn.le)
        (fun h => by have := congrArg norm h; rw [hvn] at this
                     exact (klein_norm_lt_one c).ne this) hh
      simpa using hn
  let z := kleinHomeomorph.symm ⟨w, by simpa using hwn⟩
  have hz : klein z = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply
    ⟨w, by simpa using hwn⟩)
  have ht := (framed_vertical_tail_iff P c z).mp (hz.symm ▸ hw)
  exact subset_closure ⟨z, hc ▸ ht.2, hz⟩

/-- The scalar position on a genuine nondegenerate original segment has its exact
closed interval order. -/
theorem lineMap_mem_subsegment_iff (a b : ℂ) (hab : a ≠ b) (s t u : ℝ) (hst : s ≤ t) :
    AffineMap.lineMap a b u ∈ segment ℝ (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) ↔
      s ≤ u ∧ u ≤ t := by
  rw [← image_segment ℝ (AffineMap.lineMap a b) s t, segment_eq_Icc hst,
    (AffineMap.lineMap_injective ℝ hab).mem_set_image]
  rfl

/-- Two points on the same actual original chord are genuinely collinear with its
endpoint, independently of any supplied curve parametrization. -/
theorem orient_zero_of_mem_same_segment (a b c w : ℂ)
    (hc : c ∈ segment ℝ a b) (hw : w ∈ segment ℝ a b) : orient a c w = 0 := by
  rw [segment_eq_image] at hc hw
  obtain ⟨s, _, rfl⟩ := hc
  obtain ⟨t, _, rfl⟩ := hw
  unfold orient cross
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem idealVerticalCoordinate_klein (z : ℍ) : idealVerticalCoordinate (klein z) = z.re := by
  unfold idealVerticalCoordinate
  rw [klein_one_sub_im]
  change (2 * z.re / kleinDenom z) / (2 / kleinDenom z) = z.re
  field_simp [ne_of_gt (kleinDenom_pos z)]

/-- The original geodesic support through the actual pole and an actual finite point
has exactly constant real coordinate in that same actual SL frame. -/
theorem framed_re_eq_of_collinear (P : SL(2, ℝ)) (c z : ℍ)
    (hc : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
      (klein c) (klein z) = 0) : (P⁻¹ • z).re = (P⁻¹ • c).re := by
  let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I
  have hv : ‖v‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P)
      (by simp : Complex.I ∈ closedBall (0 : ℂ) 1)
    simpa only [mem_closedBall, dist_zero_right] using hh
  have hbase : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) v = Complex.I := by
    dsimp only [v]
    rw [map_inv, kleinAction_inv_closedDisk _ (by simp)]
  have hzero := (slKleinAction_orient_zero_iff P⁻¹ v (klein c) (klein z)
    hv (klein_norm_lt_one c).le (klein_norm_lt_one z).le).mpr hc
  rw [hbase, kleinAction_klein, kleinAction_klein] at hzero
  change orient Complex.I (klein (P⁻¹ • c)) (klein (P⁻¹ • z)) = 0 at hzero
  have hi : (klein (P⁻¹ • c)).im < 1 :=
    (Complex.im_le_norm _).trans_lt (klein_norm_lt_one _)
  rw [ideal_support_orientation_formula _ hi] at hzero
  have hpos : 0 < 2 * (1 - (klein (P⁻¹ • c)).im) / kleinDenom (P⁻¹ • z) :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr hi)) (kleinDenom_pos _)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpos.ne')
  rwa [idealVerticalCoordinate_klein] at he

/-- Along the true support, the OPEN removed cusp tail is exactly the closed geodesic
tail without its finite cut endpoint; the ideal endpoint is never a point of ℍ. -/
theorem framed_strict_tail_iff (P : SL(2, ℝ)) (Y : ℝ) (c z : ℍ)
    (hc : (P⁻¹ • c).im = Y)
    (hline : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
      (klein c) (klein z) = 0) :
    Y < (P⁻¹ • z).im ↔ klein z ∈ segment ℝ (klein c)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) ∧ klein z ≠ klein c := by
  have hre := framed_re_eq_of_collinear P c z hline
  rw [framed_vertical_tail_iff, hc]
  constructor
  · intro hh
    refine ⟨⟨hre, hh.le⟩, fun he => ?_⟩
    have hz : z = c := kleinHomeomorph.injective (Subtype.ext he)
    rw [hz, hc] at hh
    exact (lt_irrefl Y) hh
  · rintro ⟨⟨_, hle⟩, hne⟩
    apply hle.lt_of_ne
    intro he
    apply hne
    have hcz : P⁻¹ • z = P⁻¹ • c := by
      apply UpperHalfPlane.ext
      exact Complex.ext hre (by
        change (P⁻¹ • z).im = (P⁻¹ • c).im
        exact he.symm.trans hc.symm)
    exact congrArg klein ((MulAction.injective P⁻¹) hcz)

end WP.Geometry.RetainedSides
