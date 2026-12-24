import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialStripIntervals

/-! Across consecutive open intervals, an actual cuff crosses the
literal common side of the two different original physical tiles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan WP.Geometry.RetainedSides
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

private theorem actual_origin_axial_open_chord_orientation_zero {x y q : ℂ}
    (hq : q ∈ openSegment ℝ x y) : orient x y q = 0 := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hq
  rw [orient_combo _ _ _ _ _ _ hab,orient_self_left,orient_self_right,mul_zero,mul_zero,add_zero]

private theorem actual_origin_axial_crossing_point_in_closed_tile
    (B : SL(2, ℝ)) (s : ActualOriginLiftedDirectedSide S i) (r : ℝ)
    (h : ActualOriginAxialSideCrosses S i B s r) :
    klein (B • axis r) ∈ actualOriginLiftedFanTriangle S i s.1 := by
  let v := actualOriginLiftedFanVertex S i s.1
  have hSub : ({v s.2,v (s.2+1)} : Set ℂ) ⊆ {v 0,v 1,v 2} := by
    rcases s with ⟨t,k⟩
    fin_cases k <;> simp [Set.insert_subset_iff]
  exact convexHull_mono hSub (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ _ _ h)

private theorem actual_origin_axial_crossing_not_in_tile_interior
    (B : SL(2, ℝ)) (s : ActualOriginLiftedDirectedSide S i) (r : ℝ)
    (h : ActualOriginAxialSideCrosses S i B s r) (t : ActualOriginLiftedFanCell S i) :
    klein (B • axis r) ∉ interior (actualOriginLiftedFanTriangle S i t) := by
  intro hI
  let q := klein (B • axis r)
  by_cases he : t = s.1
  · subst t
    let v := actualOriginLiftedFanVertex S i s.1
    have hO := (actual_origin_lifted_fan_vertex_geometry S i s.1).2
    have hT : actualOriginLiftedFanTriangle S i s.1 = convexHull ℝ {v 0,v 1,v 2} := rfl
    have hz : orient (v s.2) (v (s.2+1)) q = 0 :=
      actual_origin_axial_open_chord_orientation_zero h
    rw [hT,ideal_triangle_interior_iff_chord_signs _ _ _ _ hO] at hI
    rcases s with ⟨t,k⟩
    fin_cases k
    · exact hI.1.ne' hz
    · exact hI.2.1.ne' hz
    · exact hI.2.2.ne' hz
  · obtain ⟨a,b,c,d,hABC,hBAD,hSeg,hT,_⟩ := actual_origin_lifted_fan_contact_is_paired_side
      S i t s.1 he q (klein_norm_lt_one _) (interior_subset hI)
      (actual_origin_axial_crossing_point_in_closed_tile S i B s r h)
    change q ∈ interior (actualOriginLiftedFanTriangle S i t) at hI
    rw [hT,ideal_triangle_interior_iff_chord_signs _ _ _ _ hABC] at hI
    exact hI.1.ne' (actual_origin_axial_open_chord_orientation_zero hSeg)

private theorem actual_origin_klein_axis_im_strict_mono :
    StrictMono (fun r => (klein (axis r)).im) := by
  intro a b hab
  apply lt_of_not_ge
  intro he
  have hd := (klein_im_le_iff_of_re_eq (axis b) (axis a) (by simp)).mp he
  rw [axis_im,axis_im] at hd
  exact (not_le_of_gt (Real.exp_lt_exp.mpr hab)) hd

private theorem actual_origin_axial_in_segment_between (B : SL(2, ℝ)) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) :
    klein (B • axis b) ∈ segment ℝ (klein (B • axis a)) (klein (B • axis c)) := by
  let w (r : ℝ) := klein (axis r)
  have hm := actual_origin_klein_axis_im_strict_mono
  have hGap : 0 < (w c).im-(w a).im := sub_pos.mpr (hm (hab.trans hbc))
  let x := ((w c).im-(w b).im)/((w c).im-(w a).im)
  let y := ((w b).im-(w a).im)/((w c).im-(w a).im)
  have hSeg : w b ∈ segment ℝ (w a) (w c) := by
    refine ⟨x,y,div_nonneg (sub_nonneg.mpr (hm hbc).le) hGap.le,
      div_nonneg (sub_nonneg.mpr (hm hab).le) hGap.le,?_,?_⟩
    · dsimp only [x,y]
      rw [←add_div]
      exact (div_eq_iff hGap.ne').mpr (by ring)
    · apply Complex.ext
      · have hRe (r : ℝ) : (w r).re = 0 := by
          change 2*(axis r).re / kleinDenom (axis r) = 0
          simp
        simp only [Complex.add_re,Complex.smul_re,hRe,smul_zero,add_zero]
      · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,x,y,div_mul_eq_mul_div,
          ←add_div]
        apply (div_eq_iff hGap.ne').mpr
        ring
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  have hMoved := (kleinAction_mem_segment_iff G (w a) (w c) (w b)
    (klein_norm_lt_one _).le (klein_norm_lt_one _).le (klein_norm_lt_one _).le).mpr hSeg
  change klein (G • axis b) ∈ segment ℝ (klein (G • axis a)) (klein (G • axis c))
  simpa only [w,kleinAction_klein] using hMoved

/-- The two successor intervals at a genuine cuff crossing are distinct
tiles paired along their common original physical side. -/
theorem actual_origin_axial_successive_crossing_is_physical_step
    (B : SL(2, ℝ)) (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (s : ActualOriginLiftedDirectedSide S i) (hCross : ActualOriginAxialSideCrosses S i B s b)
    (t u : ActualOriginLiftedFanCell S i)
    (ht : ∀ r ∈ Ioo a b, klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t))
    (hu : ∀ r ∈ Ioo b c, klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i u)) :
    ActualOriginLiftedFanStep S i t u := by
  have hne : t ≠ u := by
    intro he
    subst u
    obtain ⟨x,hX⟩ := exists_between hab
    obtain ⟨y,hY⟩ := exists_between hbc
    have hSeg := actual_origin_axial_in_segment_between B hX.2 hY.1
    have htC : Convex ℝ (actualOriginLiftedFanTriangle S i t) := convex_convexHull _ _
    exact actual_origin_axial_crossing_not_in_tile_interior S i B s b hCross t
      (htC.interior.segment_subset (ht x hX) (hu y hY) hSeg)
  let f (r : ℝ) := klein (B • axis r)
  have hf : Continuous f := continuous_klein.comp
    ((isometry_smul ℍ B).continuous.comp isometry_axis.continuous)
  have hClosed (v : ActualOriginLiftedFanCell S i) :
      IsClosed (f ⁻¹' actualOriginLiftedFanTriangle S i v) := by
    apply IsClosed.preimage hf
    unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
    exact ((Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ).isClosed
  have htB : f b ∈ actualOriginLiftedFanTriangle S i t := by
    have hSub : Ioo a b ⊆ f ⁻¹' actualOriginLiftedFanTriangle S i t := by
      intro r hr
      change f r ∈ actualOriginLiftedFanTriangle S i t
      exact interior_subset (ht r hr)
    apply closure_minimal hSub (hClosed t)
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le,le_rfl⟩
  have huB : f b ∈ actualOriginLiftedFanTriangle S i u := by
    have hSub : Ioo b c ⊆ f ⁻¹' actualOriginLiftedFanTriangle S i u := by
      intro r hr
      change f r ∈ actualOriginLiftedFanTriangle S i u
      exact interior_subset (hu r hr)
    apply closure_minimal hSub (hClosed u)
    rw [closure_Ioo hbc.ne]
    exact ⟨le_rfl,hbc.le⟩
  obtain ⟨x,y,z,w,hXYZ,hYXW,hSide,hT,hU⟩ := actual_origin_lifted_fan_contact_is_paired_side
    S i t u hne (f b) (klein_norm_lt_one _) htB huB
  exact ⟨hne,x,y,z,w,hXYZ,hYXW,hT,hU,f b,hSide,klein_norm_lt_one _⟩

end WP.V5.Brownian.BC
