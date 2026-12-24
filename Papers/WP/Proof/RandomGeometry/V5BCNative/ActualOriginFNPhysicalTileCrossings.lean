import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialInteriorBridge
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialFiniteSideEvents

/-! Each physical tile met by the original cuff axis has precisely the
two possible cyclic arrangements of its crossing sides in the true
axial frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicDirichlet WP.Geometry.RetainedSides

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

private theorem actual_origin_axial_local_finite_corner
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (t : Cell) (k : Fin 3) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    ∃ x : ℝ, x ≠ 0 ∧ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal x) =
      actualOriginLiftedFanVertex S i t k := by
  intro B
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let v := actualOriginLiftedFanVertex S i t k
  let w := kleinAction G⁻¹ v
  have hV := (actual_origin_lifted_fan_vertex_geometry S i t).1 k
  have hW : ‖w‖ = 1 := (kleinAction_norm_one_iff _ hV.le).mpr hV
  have hMove : kleinAction G w = v :=
    kleinAction_inv_closedDisk G⁻¹ (by simpa only [mem_closedBall,dist_zero_right] using hV.le)
  have hNo := actual_origin_axial_deck_does_not_fix_fan_corner S i γ hγ t k
  have hFrame := actual_origin_axial_conjugator_endpoints (γ : SL(2, ℝ)) hγ
  have hNI : w ≠ Complex.I := by
    intro he
    have hFix := hFrame.1
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
      (kleinAction G Complex.I) = kleinAction G Complex.I at hFix
    rw [←he,hMove] at hFix
    exact hNo hFix
  obtain ⟨x,hx⟩ := actual_origin_finite_ideal_coordinate_exists w hW hNI
  refine ⟨x,?_,hx ▸ hMove⟩
  intro he
  have hFix := hFrame.2
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
    (kleinAction G (finiteKleinIdeal 0)) = kleinAction G (finiteKleinIdeal 0) at hFix
  rw [←he,hx,hMove] at hFix
  exact hNo hFix

private theorem actual_origin_axial_normalized_edge_crossing
    (B : SL(2, ℝ)) (t : Cell) (k : Fin 3) (x y r : ℝ)
    (hX : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal x) =
      actualOriginLiftedFanVertex S i t k)
    (hY : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal y) =
      actualOriginLiftedFanVertex S i t (k + 1))
    (h : klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal y)) :
    ActualOriginAxialSideCrosses S i B (t,k) r := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  have he := (kleinAction_mem_segment_iff G (finiteKleinIdeal x) (finiteKleinIdeal y)
    (klein (axis r)) (finiteKleinIdeal_norm x).le (finiteKleinIdeal_norm y).le
    (klein_norm_lt_one _).le).mpr (openSegment_subset_segment ℝ _ _ h)
  rw [kleinAction_klein,hX,hY] at he
  have hNe (j : Fin 3) : actualOriginLiftedFanVertex S i t j ≠ klein (B • axis r) := by
    intro he'
    have hn := (actual_origin_lifted_fan_vertex_geometry S i t).1 j
    rw [he'] at hn
    exact (klein_norm_lt_one (B • axis r)).ne hn
  exact mem_openSegment_of_ne_left_right (hNe k) (hNe (k + 1)) he

private theorem actual_origin_axial_finite_corner_start
    (B : SL(2, ℝ)) (t : Cell) (x : Fin 3 → ℝ)
    (hX : ∀ k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal (x k)) =
      actualOriginLiftedFanVertex S i t k) :
    ∃ k : Fin 3, x k < x (k + 1) ∧ x (k + 1) < x (k + 2) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let v := actualOriginLiftedFanVertex S i t
  have hV := (actual_origin_lifted_fan_vertex_geometry S i t).2
  obtain ⟨k,_,hMin⟩ := Set.exists_min_image univ x (finite_univ : (univ : Set (Fin 3)).Finite)
    Set.univ_nonempty
  have hO : 0 < orient (finiteKleinIdeal (x k)) (finiteKleinIdeal (x (k + 1)))
      (finiteKleinIdeal (x (k + 2))) := by
    have hMove := (kleinAction_orient_sign_closed G (finiteKleinIdeal (x k))
      (finiteKleinIdeal (x (k + 1))) (finiteKleinIdeal (x (k + 2)))
      (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le).1
    rw [show G.val.det = 1 from B.det_coe,one_pow,one_mul,hX,hX,hX] at hMove
    apply hMove.mp
    fin_cases k
    · exact hV
    · exact (orient_cyclic (v 0) (v 1) (v 2)) ▸ hV
    · exact (orient_cyclic (v 2) (v 0) (v 1)).symm ▸ hV
  have hXB : x k < x (k + 1) := lt_of_le_of_ne (hMin (k + 1) (mem_univ _)) (by
    intro h
    rw [h] at hO
    simp [orient,cross] at hO)
  have hXC : x k < x (k + 2) := lt_of_le_of_ne (hMin (k + 2) (mem_univ _)) (by
    intro h
    rw [h,orient_self_left] at hO
    exact (lt_irrefl _ hO))
  refine ⟨k,hXB,?_⟩
  rcases lt_trichotomy (x (k + 1)) (x (k + 2)) with h | h | h
  · exact h
  · rw [h,orient_self_right] at hO
    exact (lt_irrefl _ hO).elim
  · have hNeg := actual_origin_finite_axial_triangle_orientation hXC h
    have he : orient (finiteKleinIdeal (x k)) (finiteKleinIdeal (x (k + 2)))
        (finiteKleinIdeal (x (k + 1))) =
          -orient (finiteKleinIdeal (x k)) (finiteKleinIdeal (x (k + 1)))
            (finiteKleinIdeal (x (k + 2))) := by
      unfold orient cross
      ring
    rw [he] at hNeg
    linarith only [hO,hNeg]

/-- An actual lifted tile has three finite nonzero axial pole coordinates,
in the same physical cyclic order after an explicit cyclic rotation. -/
theorem actual_origin_fn_cuff_tile_ordered_finite_poles
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (t : Cell) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    ∃ (x : Fin 3 → ℝ) (k : Fin 3),
      (∀ j, x j ≠ 0 ∧ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal (x j)) =
        actualOriginLiftedFanVertex S i t j) ∧ x k < x (k + 1) ∧ x (k + 1) < x (k + 2) := by
  intro B
  choose x hx using actual_origin_axial_local_finite_corner S i γ hγ t
  obtain ⟨k,hK⟩ := actual_origin_axial_finite_corner_start S i B t x (fun j => (hx j).2)
  exact ⟨x,k,hx,hK⟩

/-- On a genuine tile met by the actual cuff, its finite axial poles have
both signs. The physical entry and exit are the corresponding two
opposite-sign sides, in the actual traversal order. -/
theorem actual_origin_fn_cuff_tile_entry_exit
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (t : Cell)
    (hMeet : ∃ w, klein (conjugator _ hγ • axis w) ∈
      interior (actualOriginLiftedFanTriangle S i t)) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    ∃ (x : Fin 3 → ℝ) (k : Fin 3),
      (∀ j, x j ≠ 0 ∧ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal (x j)) =
        actualOriginLiftedFanVertex S i t j) ∧
      x k < x (k + 1) ∧ x (k + 1) < x (k + 2) ∧ x k < 0 ∧ 0 < x (k + 2) ∧
      let b := x (k + 1)
      let q := actualOriginAxisCrossingParameter (x k) (x (k + 2))
      ActualOriginAxialSideCrosses S i B (t,k + 2) q ∧
      ((0 < b ∧ let p := actualOriginAxisCrossingParameter (x k) b
                p < q ∧ ActualOriginAxialSideCrosses S i B (t,k) p) ∨
        (b < 0 ∧ let p := actualOriginAxisCrossingParameter b (x (k + 2))
                 p < q ∧ ActualOriginAxialSideCrosses S i B (t,k + 1) p)) := by
  intro B
  obtain ⟨x,k,hX,h₁,h₂⟩ := actual_origin_fn_cuff_tile_ordered_finite_poles S i γ hγ t
  obtain ⟨w,hw⟩ := hMeet
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let v := actualOriginLiftedFanVertex S i t
  let z := klein (axis w)
  let q := klein (B • axis w)
  let a := finiteKleinIdeal (x k)
  let b := finiteKleinIdeal (x (k + 1))
  let c := finiteKleinIdeal (x (k + 2))
  have hk₂ : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hk₀ : k + 2 + 1 = k := by fin_cases k <;> rfl
  have hOrient := (actual_origin_lifted_fan_vertex_geometry S i t).2
  have hPos := (ideal_triangle_interior_iff_chord_signs _ _ _ _ hOrient).mp hw
  have hZ : kleinAction G z = q := kleinAction_klein G _
  have hSig (j : Fin 3) : 0 < orient (v j) (v (j + 1)) q := by
    fin_cases j
    · exact hPos.1
    · exact hPos.2.1
    · exact hPos.2.2
  have hSig' (j : Fin 3) :
      0 < orient (finiteKleinIdeal (x j)) (finiteKleinIdeal (x (j + 1))) z := by
    have h := (kleinAction_orient_sign_closed G (finiteKleinIdeal (x j))
      (finiteKleinIdeal (x (j + 1))) z (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le
      (klein_norm_lt_one _).le).1
    rw [show G.val.det = 1 from B.det_coe,one_pow,one_mul,(hX j).2,(hX (j + 1)).2,hZ] at h
    exact h.mp (hSig j)
  have hB := hSig' (k + 1)
  have hC := hSig' (k + 2)
  rw [hk₂] at hB
  rw [hk₀] at hC
  have hQ : z ∈ convexHull ℝ ({a,b,c} : Set ℂ) := interior_subset
    ((ideal_triangle_interior_iff_chord_signs a b c z
      (actual_origin_finite_axial_triangle_orientation h₁ h₂)).mpr ⟨hSig' k,hB,hC⟩)
  have hz : z.re = 0 := by
    change 2*(axis w).re / kleinDenom (axis w) = 0
    rw [axis_re,mul_zero,zero_div]
  have ha : x k < 0 := by
    by_contra! h
    have h0 : 0 < x k := lt_of_le_of_ne h (Ne.symm (hX k).1)
    have hQ' : z ∈ {y : ℂ | 0 < y.re} := by
      apply convexHull_min _ ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap) hQ
      rintro _ (rfl | rfl | rfl)
      · exact div_pos (mul_pos (by norm_num) h0) (by positivity)
      · exact div_pos (mul_pos (by norm_num) (h0.trans h₁)) (by positivity)
      · exact div_pos (mul_pos (by norm_num) ((h0.trans h₁).trans h₂)) (by positivity)
    exact (lt_irrefl (0 : ℝ)) (hz ▸ hQ')
  have hc : 0 < x (k + 2) := by
    by_contra! h
    have h0 : x (k + 2) < 0 := lt_of_le_of_ne h (hX (k + 2)).1
    have hQ' : z ∈ {y : ℂ | y.re < 0} := by
      apply convexHull_min _ ((convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap) hQ
      rintro _ (rfl | rfl | rfl)
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ((h₁.trans h₂).trans h0))
          (by positivity)
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (h₂.trans h0))
          (by positivity)
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h0) (by positivity)
    exact (lt_irrefl (0 : ℝ)) (hz ▸ hQ')
  have hLast : kleinAction G (finiteKleinIdeal (x k)) =
      actualOriginLiftedFanVertex S i t (k + 2+1) := hk₀.symm ▸ (hX k).2
  refine ⟨x,k,hX,h₁,h₂,ha,hc,?_,?_⟩
  · apply actual_origin_axial_normalized_edge_crossing S i B t (k + 2) (x (k + 2)) (x k)
      _ (hX (k + 2)).2 hLast
    rw [openSegment_symm]
    exact actual_origin_axis_crossing_parameter_mem_open_chord ha hc
  · rcases lt_or_gt_of_ne (hX (k + 1)).1 with h | h
    · have hE := actual_origin_fn_two_negative_axis_entry_exit h₁ h hc
      refine Or.inr ⟨h,hE.1,?_⟩
      exact actual_origin_axial_normalized_edge_crossing S i B t (k + 1) (x (k + 1)) (x (k + 2))
        _ (hX (k + 1)).2 (hk₂.symm ▸ (hX (k + 2)).2) hE.2.1
    · have hE := actual_origin_fn_one_negative_axis_entry_exit ha h h₂
      refine Or.inl ⟨h,hE.1,?_⟩
      exact actual_origin_axial_normalized_edge_crossing S i B t k (x k) (x (k + 1))
        _ (hX k).2 (hX (k + 1)).2 hE.2.1

private theorem actual_origin_axial_sorted_interior_transport
    (B : SL(2, ℝ)) (t : Cell) (x : Fin 3 → ℝ) (k : Fin 3) (r : ℝ)
    (hX : ∀ j, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal (x j)) =
      actualOriginLiftedFanVertex S i t j)
    (h₁ : x k < x (k + 1)) (h₂ : x (k + 1) < x (k + 2))
    (hIn : klein (axis r) ∈ interior (convexHull ℝ
      ({finiteKleinIdeal (x k),finiteKleinIdeal (x (k + 1)),finiteKleinIdeal (x (k + 2))} :
        Set ℂ))) :
    klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let v := actualOriginLiftedFanVertex S i t
  let z := klein (axis r)
  let q := klein (B • axis r)
  have hZ : kleinAction G z = q := kleinAction_klein G _
  have hOrient := (actual_origin_lifted_fan_vertex_geometry S i t).2
  have hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ ({v 0,v 1,v 2} : Set ℂ) := rfl
  have hFin : ({v 0,v 1,v 2} : Set ℂ) = {v k,v (k + 1),v (k + 2)} := by
    ext w
    fin_cases k <;> simp only [mem_insert_iff,mem_singleton_iff] <;> tauto
  rw [hT,hFin]
  have hPos : 0 < orient (v k) (v (k + 1)) (v (k + 2)) := by
    fin_cases k
    · exact hOrient
    · exact (orient_cyclic (v 0) (v 1) (v 2)) ▸ hOrient
    · exact (orient_cyclic (v 2) (v 0) (v 1)).symm ▸ hOrient
  have hIn' := (ideal_triangle_interior_iff_chord_signs _ _ _ _
    (actual_origin_finite_axial_triangle_orientation h₁ h₂)).mp hIn
  have hLift (j l : Fin 3)
      (h : 0 < orient (finiteKleinIdeal (x j)) (finiteKleinIdeal (x l)) z) :
      0 < orient (v j) (v l) q := by
    have he := (kleinAction_orient_sign_closed G (finiteKleinIdeal (x j))
      (finiteKleinIdeal (x l)) z (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le
      (klein_norm_lt_one _).le).1
    rw [show G.val.det = 1 from B.det_coe,one_pow,one_mul,hX j,hX l,hZ] at he
    exact he.mpr h
  exact (ideal_triangle_interior_iff_chord_signs _ _ _ _ hPos).mpr
    ⟨hLift _ _ hIn'.1,hLift _ _ hIn'.2.1,hLift _ _ hIn'.2.2⟩

/-- A genuine cuff crossing of any physical ideal side also crosses the
interior of that side's tile. This identifies the signed side insertion
as one of the actual interior contacts counted by the period strip. -/
theorem actual_origin_fn_axial_side_crossing_enters_tile
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : Cell) (j : Fin 3) (r : ℝ)
    (hSide : ActualOriginAxialSideCrosses S i (conjugator _ hγ) (t, j) r) :
    ∃ w, klein (conjugator _ hγ • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
  let B := conjugator (γ : SL(2, ℝ)) hγ
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  obtain ⟨x,k,hX,h₁,h₂⟩ := actual_origin_fn_cuff_tile_ordered_finite_poles S i γ hγ t
  let z := klein (axis r)
  have hZ : kleinAction G z = klein (B • axis r) := kleinAction_klein G _
  have hSeg : z ∈ segment ℝ (finiteKleinIdeal (x j)) (finiteKleinIdeal (x (j + 1))) := by
    apply (kleinAction_mem_segment_iff G _ _ z (finiteKleinIdeal_norm _).le
      (finiteKleinIdeal_norm _).le (klein_norm_lt_one _).le).mp
    rw [(hX j).2,(hX (j + 1)).2,hZ]
    exact openSegment_subset_segment ℝ _ _ hSide
  have hz : z.re = 0 := by
    change 2*(axis r).re / kleinDenom (axis r) = 0
    rw [axis_re,mul_zero,zero_div]
  have hIndex (j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
    fin_cases k <;> fin_cases j <;> decide
  have ha : x k < 0 := by
    by_contra! hn
    have h₀ : 0 < x k := lt_of_le_of_ne hn (Ne.symm (hX k).1)
    have hAll (j : Fin 3) : 0 < x j := by
      rcases hIndex j with rfl | rfl | rfl
      · exact h₀
      · exact h₀.trans h₁
      · exact h₀.trans (h₁.trans h₂)
    have hP (j : Fin 3) : finiteKleinIdeal (x j) ∈ {v : ℂ | 0 < v.re} :=
      div_pos (mul_pos (by norm_num) (hAll j)) (by positivity)
    have hConv : Convex ℝ {v : ℂ | 0 < v.re} :=
      (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
    have h := hConv.segment_subset (hP j) (hP (j + 1)) hSeg
    exact (lt_irrefl (0 : ℝ)) (hz ▸ h)
  have hc : 0 < x (k + 2) := by
    by_contra! hn
    have h₀ : x (k + 2) < 0 := lt_of_le_of_ne hn (hX (k + 2)).1
    have hAll (j : Fin 3) : x j < 0 := by
      rcases hIndex j with rfl | rfl | rfl
      · exact (h₁.trans h₂).trans h₀
      · exact h₂.trans h₀
      · exact h₀
    have hP (j : Fin 3) : finiteKleinIdeal (x j) ∈ {v : ℂ | v.re < 0} :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (hAll j)) (by positivity)
    have hConv : Convex ℝ {v : ℂ | v.re < 0} :=
      (convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
    have h := hConv.segment_subset (hP j) (hP (j + 1)) hSeg
    exact (lt_irrefl (0 : ℝ)) (hz ▸ h)
  rcases lt_or_gt_of_ne (hX (k + 1)).1 with h | h
  · have he := actual_origin_fn_two_negative_axis_entry_exit h₁ h hc
    obtain ⟨w,hw⟩ := exists_between he.1
    exact ⟨w,actual_origin_axial_sorted_interior_transport S i B t x k w (fun j => (hX j).2)
      h₁ h₂ (actual_origin_fn_two_negative_axis_inside_between_crossings h₁ h hc hw)⟩
  · have he := actual_origin_fn_one_negative_axis_entry_exit ha h h₂
    obtain ⟨w,hw⟩ := exists_between he.1
    exact ⟨w,actual_origin_axial_sorted_interior_transport S i B t x k w (fun j => (hX j).2)
      h₁ h₂ (actual_origin_fn_one_negative_axis_inside_between_crossings ha h h₂ hw)⟩

end WP.V5.Brownian.BC
