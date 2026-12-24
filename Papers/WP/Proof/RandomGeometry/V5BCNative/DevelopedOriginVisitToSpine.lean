import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedVisitDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpineWalk
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSingleContourPeriod

/-! Convert a full original open visit's ordinate on the physical red
frontier to a quantitative bound to its two indexed clipped endpoints. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

private theorem finiteOrigin_dual_edge_dist_to_clipped_endpoints
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (v w : Vertex (.inl t.val)) (j : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w 0) (z : ℍ) :
    let R := F.realize t
    let p := finiteOriginClippedSpinePoint t R v
    let c := finiteOriginClippedSpinePoint t R w
    z ∈ finiteOriginOpenDualEdge t R v w 1 →
    dist z p ≤ finiteOriginUnitCuspDepth F t z + dist p c ∧
      dist z c ≤ finiteOriginUnitCuspDepth F t z + dist p c := by
  intro R p c hz
  have hSides := actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j 0 hSide
  cases hV : vertexAngles (.inl t.val) v with
  | none =>
    have hSome : (vertexAngles (.inl t.val) w).isSome := by
      simpa only [hV,Option.isSome_none,Bool.false_eq_true,false_or] using hSides
    obtain ⟨ef,hW⟩ := Option.isSome_iff_exists.mp hSome
    have hj := actual_adjacent_folded_parent_side_eq_zero t v w j 0 hSide hV
    rw [hj] at hSide
    have hZ : klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (w,1))
        (finiteOriginKleinDualCenter t R (v,1)) := by
      rw [segment_symm]
      exact hz.1
    have h := finiteOrigin_folded_visit_dist_le_depth_add_edge F t w v 0 (.inr hSide) hV ef hW z hZ
    rw [dist_comm p c]
    exact ⟨h.2,h.1⟩
  | some ab =>
    cases hW : vertexAngles (.inl t.val) w with
    | none =>
      exact finiteOrigin_folded_visit_dist_le_depth_add_edge F t v w j (.inl hSide) hW ab hV z hz.1
    | some ef =>
      have hChord : klein z ∈ segment ℝ (klein p) (klein c) := by
        rw [finiteOriginClippedSpinePoint_cubic_dual_center t R v ab hV,
          finiteOriginClippedSpinePoint_cubic_dual_center t R w ef hW]
        exact hz.1
      have h := dist_add_dist_of_mem_klein_segment p c z hChord
      have hW0 := finiteOrigin_unit_cusp_depth_nonneg F t z
      rw [dist_comm z p]
      constructor <;> linarith only [h,hW0,dist_nonneg (x:=p) (y:=z),dist_nonneg (x:=z) (y:=c)]

/-- For a true clock row, a point of the open red arc is within its
actual cusp depth plus the indexed clipped length of either adjacent
actual vertex. Distances use the original quotient, with the deck
identified by the corresponding original physical row. -/
theorem finiteOrigin_red_point_dist_indexed_clipped_endpoints
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (i : Fin (finiteContourOppositeVisits t.val).length)
    (l u : ℝ) (v w : Vertex (.inl t.val)) (δ : (F.realize t).cusps.lift.group)
    (hV : v.val = tagParent (finiteOppositeVisitAt t.val i).1)
    (hW : w.val = some (finiteOppositeVisitAt t.val i).1)
    (hSide : AdjacentSides (.inl t.val) v (tagParentSide (finiteOppositeVisitAt t.val i).1) w 0)
    (hOccupied : finiteOriginOpenVisitOccupied t (F.realize t) v w 1 δ l u)
    (b : ℍ) (hb : b.re ∈ Ioo l u)
    (hFront : b.im = originRedHeight (F.realize t).cusps.lift.group (finiteOriginUnitFrame t (F.realize t)) b.re) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let q := π (P • b)
    let p := finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t i.val)
    let c := finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t (i.val+1))
    dist q (π p) ≤ finiteOriginUnitCuspDepth F t (P • b) + dist p c ∧
      dist q (π c) ≤ finiteOriginUnitCuspDepth F t (P • b) + dist p c := by
  intro R P π q p c
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let Q := finiteOppositeVisitAt t.val i
  let S := P⁻¹*(δ:SL(2,ℝ))
  obtain ⟨z,hz,hZ,hRe⟩ := hOccupied b.re hb
  change S • z ∈ frontier (originHeightCell Δ P) at hZ
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  rw [frontier_originHeightCell_eq_red_graph Δ P g hg hForm] at hZ
  change (S • z).im = originRedHeight Δ P (S • z).re at hZ
  have hSame : S • z = b := UpperHalfPlane.ext_re_im hRe (by rwa [hRe,←hFront] at hZ)
  have hDeck : (δ:SL(2,ℝ)) • z = P • b := by
    rw [←hSame]
    simp only [S,mul_smul,smul_inv_smul]
  have hProj : π z = q := by
    change π z = π (P • b)
    rw [←hDeck]
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ δ z).symm
  have hDepth := finiteOrigin_unit_cusp_depth_eq_of_projection_eq F t z (P • b) hProj
  have h := finiteOrigin_dual_edge_dist_to_clipped_endpoints F t hN v w
    (tagParentSide Q.1) hSide z hz
  obtain ⟨hStart,hEnd⟩ := finiteOriginIndexedSpineVertex_at_visit t i.isLt v w
    hV hW
  change dist q (π (finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t i.val))) ≤ _ ∧
    dist q (π (finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t (i.val+1)))) ≤ _
  rw [←hProj]
  dsimp only [p,c]
  rw [hStart,hEnd]
  have hProjDist (y : ℍ) : dist (π z) (π y) ≤ dist z y :=
    WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _
  rw [hDepth] at h
  cases hDir : Q.2
  · simpa only [Q,hDir,Bool.false_eq_true,ite_false,dist_comm] using
      And.intro ((hProjDist _).trans h.2) ((hProjDist _).trans h.1)
  · simpa only [Q,hDir,ite_true] using And.intro ((hProjDist _).trans h.1) ((hProjDist _).trans h.2)

end WP.V5.Brownian.BC
