import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSeamDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles

/-! The literal terminal spine edge from a cubic point to its original
folded leaf horocycle has the logarithmic bound of BC Proposition 39. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicCusps

/-- The incoming seam midpoint of a real folded leaf is at the same
horizontal coordinate as its height-one endpoint. The additional
universal-cover distance between these points is exactly log 2. -/
theorem actual_folded_leaf_seam_dist_unit (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (w : Vertex (.inl t.val)) (hw : IsLeaf (.inl t.val) w) :
    let D := R.geometry.atlas.chart w
    let c := vertexCentre (.inl t.val) w 0
    let u : ℍ := ⟨⟨1/2,1⟩,by norm_num⟩
    dist (D • sidePoint 0 c) (D • u) = Real.log 2 := by
  intro D c u
  have hc : c = 0 := by
    show vertexCentre (.inl t.val) w 0 = 0
    rw [vertexCentre,show vertexAngles (.inl t.val) w = none from hw]
  rw [(isometry_smul ℍ D).dist_eq,hc]
  have hRe : (sidePoint 0 0).re = u.re := by norm_num [sidePoint,u]
  have hIm : (sidePoint 0 0).im = 1/2 := by norm_num [sidePoint]
  have hUnit : u.im = 1 := rfl
  rw [UpperHalfPlane.dist_of_re_eq hRe,hIm,hUnit,Real.dist_eq,
    Real.log_one,sub_zero,Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_one,zero_sub,abs_neg,abs_of_nonneg (Real.log_nonneg (by norm_num))]

/-- The actual cubic-to-folded edge reaches the corresponding labelled
canonical horocycle within the logarithmic length bound. Both endpoints
and the seam midpoint use the same original developed atlas. -/
theorem actual_cubic_to_folded_unit_horocycle_lt_log (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w 0) (hw : IsLeaf (.inl t.val) w)
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (z : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (ε : ℝ) (hε : 0 < ε) (hAngles : ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let u := R.geometry.atlas.chart w • (⟨⟨1/2,1⟩,by norm_num⟩ : ℍ)
    ∃ i : Fin (t.val.1.numLeaves+1), (R.leafLabels i).val = w ∧
      projection Γ u ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩ ∧
      dist (R.geometry.atlas.chart v • z) u < Real.log (Real.pi/ε)+Real.log 2 := by
  intro Γ u
  let c := vertexCentre (.inl t.val) v j
  let d := vertexCentre (.inl t.val) w 0
  let m := R.geometry.atlas.chart v • sidePoint j c
  have hMatch : m = R.geometry.atlas.chart w • sidePoint 0 d := by
    have h := R.geometry.atlas.edge_match v w j 0 c hSide
    change m = R.geometry.atlas.chart w • sidePoint 0 (c+d-c) at h
    rwa [add_sub_cancel_left] at h
  have h1 : dist (R.geometry.atlas.chart v • z) m < Real.log (Real.pi/ε) :=
    actual_cubic_origin_point_to_seam_lt_log t R v ab hV z hz.1 hz.2 ε hε
      hAngles.1 hAngles.2.1 hAngles.2.2 j
  have h2 : dist m u = Real.log 2 := by
    rw [hMatch]
    exact actual_folded_leaf_seam_dist_unit t R w hw
  obtain ⟨i,hi⟩ := R.leafLabels.surjective ⟨w,hw⟩
  have hW : (R.leafLabels i).val = w := congrArg Subtype.val hi
  refine ⟨i,hW,?_,(dist_triangle _ m _).trans_lt (add_lt_add_of_lt_of_le h1 h2.le)⟩
  rw [←finite_leaf_actual_unit_horocycle t R i]
  refine ⟨1/2,?_⟩
  change projection Γ (R.geometry.atlas.chart (R.leafLabels i).val • _) =
    projection Γ (R.geometry.atlas.chart w • _)
  rw [hW]

end WP.V5.Brownian.BC
