import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicVisitDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedUnitEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualSideIncidence

/-! The original physical contour has one exact point at each tree
vertex, with a unit-horocycle point chosen at every true folded leaf. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot
open WP.V5.Local WP.V5.Local.Representation

/-- An actual cubic three-site point, or the original folded-arm point
at height one, expressed in its own atlas tile coordinates. -/
def finiteOriginClippedSpineChartPoint (t : StrictFiniteTree 0) (v : Vertex (.inl t.val)) : ℍ :=
  let ab := (vertexAngles (.inl t.val) v).getD (0,0)
  let r := Real.sin ab.1/Real.sin (ab.1+ab.2)
  let y := r*Real.sin ab.2
  if h : 0 < y then ⟨⟨r*Real.cos ab.2,y⟩,h⟩ else ⟨⟨1/2,1⟩,by norm_num⟩

/-- The actual lift, shared between all visits incident to the original
vertex. A folded leaf is clipped at its own original unit horocycle. -/
def finiteOriginClippedSpinePoint (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) : ℍ :=
  R.geometry.atlas.chart v • finiteOriginClippedSpineChartPoint t v

theorem finiteOriginClippedSpineChartPoint_cubic (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ) (h : vertexAngles (.inl t.val) v = some ab) :
    let z := finiteOriginClippedSpineChartPoint t v
    let r := Real.sin ab.1/Real.sin (ab.1+ab.2)
    z.re = r*Real.cos ab.2 ∧ z.im = r*Real.sin ab.2 := by
  obtain ⟨ha,hb,hSum⟩ := vertexAngles_positive (.inl t.val) t.property v ab h
  have hy : 0 < Real.sin ab.1/Real.sin (ab.1+ab.2)*Real.sin ab.2 :=
    mul_pos (div_pos (Real.sin_pos_of_mem_Ioo ⟨ha,by linarith only [hb,hSum]⟩)
      (Real.sin_pos_of_mem_Ioo ⟨add_pos ha hb,hSum⟩))
      (Real.sin_pos_of_mem_Ioo ⟨hb,by linarith only [ha,hSum]⟩)
  simp [finiteOriginClippedSpineChartPoint,h,hy]

theorem finiteOriginClippedSpinePoint_leaf (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (h : IsLeaf (.inl t.val) v) :
    finiteOriginClippedSpinePoint t R v =
      R.geometry.atlas.chart v • (⟨⟨1/2,1⟩,by norm_num⟩ : ℍ) := by
  norm_num [finiteOriginClippedSpinePoint,finiteOriginClippedSpineChartPoint,
    show vertexAngles (.inl t.val) v = none from h]

private theorem log_two_le_of_cubic_angles (ab : ℝ × ℝ) (ε : ℝ) (hε : 0 < ε)
    (hAngles : ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) :
    Real.log 2 ≤ Real.log (Real.pi/ε) := by
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ hε).mpr
  linarith only [hAngles.1,hAngles.2.1,hAngles.2.2,hε]

/-- A leaf with a child is the implicit old root, whose actual join
uses side zero. -/
theorem actual_adjacent_folded_parent_side_eq_zero (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k)
    (hV : IsLeaf (.inl t.val) v) : j = 0 := by
  obtain ⟨_,a,ha,h | ⟨b,c,hab,hv,hj⟩⟩ := hSide
  · exact h.2.2
  · have hw := w.property
    rw [ha,hab] at hw
    change (trace (.inl t.val) (b++[c])).isSome = true at hw
    rw [FirstCut.trace_append_one] at hw
    cases ht : trace (.inl t.val) b with
    | none => simp [ht] at hw
    | some q =>
      rcases q with ⟨s,l⟩
      cases s with
      | spine n => simp [ht,nextState] at hw
      | finite s =>
        cases s with
        | nil => simp [ht,nextState] at hw
        | node a l r => simp [IsLeaf,vertexAngles,hv,ht,nodeAngles] at hV

/-- Every genuine original edge has the same logarithmic bound after
clipping any folded endpoint. This includes the edge of the old root. -/
theorem actual_adjacent_clipped_spine_points_dist_lt_log (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (u : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) u = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) :
    dist (finiteOriginClippedSpinePoint t R v) (finiteOriginClippedSpinePoint t R w) <
      2*Real.log (Real.pi/ε) := by
  have hSides := actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j k hSide
  have hk : k = 0 := hSide.1
  subst k
  let q := finiteOriginClippedSpineChartPoint t w
  let p := finiteOriginClippedSpineChartPoint t v
  cases hV : vertexAngles (.inl t.val) v with
  | none =>
    have hSome : (vertexAngles (.inl t.val) w).isSome := by
      simpa only [hV,Option.isSome_none,Bool.false_eq_true,false_or] using hSides
    obtain ⟨ef,hW⟩ := Option.isSome_iff_exists.mp hSome
    have hj := actual_adjacent_folded_parent_side_eq_zero t v w j 0 hSide hV
    subst j
    let c := vertexCentre (.inl t.val) v 0
    let d := vertexCentre (.inl t.val) w 0
    let m := R.geometry.atlas.chart v • sidePoint 0 c
    have hMatch : m = R.geometry.atlas.chart w • sidePoint 0 d := by
      have h := R.geometry.atlas.edge_match v w 0 0 c hSide
      change m = R.geometry.atlas.chart w • sidePoint 0 (c+d-c) at h
      rwa [add_sub_cancel_left] at h
    have hPV := finiteOriginClippedSpinePoint_leaf t R v hV
    have hp : dist (finiteOriginClippedSpinePoint t R v) m = Real.log 2 := by
      rw [hPV,dist_comm]
      exact actual_folded_leaf_seam_dist_unit t R v hV
    have hWangles := hAngles w ef hW
    have hq := actual_cubic_origin_point_to_seam_lt_log t R w ef hW q
      (finiteOriginClippedSpineChartPoint_cubic t w ef hW).1
      (finiteOriginClippedSpineChartPoint_cubic t w ef hW).2 ε hε
      hWangles.1 hWangles.2.1 hWangles.2.2 0
    change dist (finiteOriginClippedSpinePoint t R w) (R.geometry.atlas.chart w • sidePoint 0 d) < _ at hq
    rw [←hMatch,dist_comm] at hq
    linarith only [dist_triangle (finiteOriginClippedSpinePoint t R v) m (finiteOriginClippedSpinePoint t R w),
      hp,hq,log_two_le_of_cubic_angles ef ε hε hWangles]
  | some ab =>
    have hP := finiteOriginClippedSpineChartPoint_cubic t v ab hV
    have hVangles := hAngles v ab hV
    cases hW : vertexAngles (.inl t.val) w with
    | none =>
      obtain ⟨_,_,_,h⟩ := actual_cubic_to_folded_unit_horocycle_lt_log t R v w j hSide hW ab hV p hP ε hε hVangles
      rw [finiteOriginClippedSpinePoint_leaf t R w hW]
      change dist (finiteOriginClippedSpinePoint t R v) _ < _ at h
      linarith only [h,log_two_le_of_cubic_angles ab ε hε hVangles]
    | some ef =>
      exact actual_adjacent_cubic_origin_points_dist_lt_two_log t R v w ab ef hV hW j 0 hSide p q
        hP (finiteOriginClippedSpineChartPoint_cubic t w ef hW) ε hε hVangles (hAngles w ef hW)

end WP.V5.Brownian.BC
