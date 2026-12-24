import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitToSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpineLeaf
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourNearestLeafGap

/-! The physical contour wave reaches the actual nearest-time labelled
unit horocycle on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WP.V5.Brownian
open WP.V5.Local WP.V5.Local.Representation

/-- Actual metric distance from the physical red foot to the Borel point
of the closest original leaf-time horocycle is bounded by its genuine
cusp depth plus the length of the bounded original contour block. -/
theorem finiteOrigin_red_foot_dist_nearest_original_leaf
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (s : I) (i : Fin (finiteContourOppositeVisits t.val).length)
    (hClock : ((i.val:ℕ):ℝ) ≤ ((finiteContourOppositeVisits t.val).length:ℝ)*(s:ℝ) ∧
      ((finiteContourOppositeVisits t.val).length:ℝ)*(s:ℝ) ≤ ((i.val+1:ℕ):ℝ))
    (l u : ℝ) (v w : Vertex (.inl t.val)) (δ : (F.realize t).cusps.lift.group)
    (hV : v.val = tagParent (finiteOppositeVisitAt t.val i).1)
    (hW : w.val = some (finiteOppositeVisitAt t.val i).1)
    (hSide : AdjacentSides (.inl t.val) v (tagParentSide (finiteOppositeVisitAt t.val i).1) w 0)
    (hOccupied : finiteOriginOpenVisitOccupied t (F.realize t) v w 1 δ l u)
    (b : ℍ) (hb : b.re ∈ Ioo l u)
    (hFront : b.im = originRedHeight (F.realize t).cusps.lift.group (finiteOriginUnitFrame t (F.realize t)) b.re) :
    let R := F.realize t
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let P := finiteOriginUnitFrame t R
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let times := actualOppositeContourLeafTimes t.val.1.numLeaves t
    let a := finitePhysicalLeafAddressAt t (nearestLeafIndex times s)
    let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
    dist (π (P • b)) (π (finiteLeafHorocycleRepresentative t a)) ≤
      finiteOriginUnitCuspDepth F t (P • b) + (2*(H:ℝ)+6)*(2*Real.log (Real.pi/ε))+1 := by
  intro R P π times a H
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let D := (finiteContourOppositeVisits t.val).length
  let A := 2*Real.log (Real.pi/ε)
  let q := π (P • b)
  let point (j : ℕ) := finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t j)
  let rep := finiteLeafHorocycleRepresentative t a
  have hBase := (finiteOrigin_red_point_dist_indexed_clipped_endpoints F t hN i l u v w δ
    hV hW hSide hOccupied b hb hFront).1
  have hOne := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles i.val (i.val+1)
    (by omega) i.isLt
  change dist (point i.val) (point (i.val+1)) ≤ ((i.val+1-i.val:ℕ):ℝ)*A at hOne
  rw [show (i.val+1-i.val:ℕ) = 1 by omega,Nat.cast_one,one_mul] at hOne
  have hA : 0 ≤ A := dist_nonneg.trans hOne
  obtain ⟨k,hk,hTime,hAddress,hLeaf⟩ :=
    finiteOriginIndexedSpine_original_leaf_time t t.val.1.numLeaves (nearestLeafIndex times s)
  have hGap := actualOppositeContour_nearestLeaf_step_bound t s
  change (D:ℝ)*|(s:ℝ)-(times (nearestLeafIndex times s):ℝ)| ≤ 2*(H:ℝ)+4 at hGap
  change (D:ℝ)*(times (nearestLeafIndex times s):ℝ) = (k:ℝ) at hTime
  rw [←abs_of_nonneg (show 0 ≤ (D:ℝ) by positivity),←abs_mul,mul_sub,hTime] at hGap
  have hClock₀ : |(i.val:ℝ)-(D:ℝ)*(s:ℝ)| ≤ 1 := by
    have hI := hClock.1
    have hJ := hClock.2
    change (i.val:ℝ) ≤ (D:ℝ)*(s:ℝ) at hI
    change (D:ℝ)*(s:ℝ) ≤ ((i.val+1:ℕ):ℝ) at hJ
    rw [Nat.cast_add,Nat.cast_one] at hJ
    rw [abs_of_nonpos (sub_nonpos.mpr hI)]
    linarith only [hJ]
  have hSteps : |(i.val:ℝ)-(k:ℝ)| ≤ 2*(H:ℝ)+5 := by
    have h := abs_sub_le (i.val:ℝ) ((D:ℝ)*(s:ℝ)) (k:ℝ)
    linarith only [h,hClock₀,hGap]
  have hWalk : dist (point i.val) (point k) ≤ |(i.val:ℝ)-(k:ℝ)| * A := by
    by_cases hi : i.val ≤ k
    · have h := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles i.val k hi hk
      change dist (point i.val) (point k) ≤ ((k-i.val:ℕ):ℝ)*A at h
      rw [Nat.cast_sub hi] at h
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
      exact h
    · have hi' : k ≤ i.val := (lt_of_not_ge hi).le
      have h := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles k i.val hi' i.isLt.le
      change dist (point k) (point i.val) ≤ ((i.val-k:ℕ):ℝ)*A at h
      rw [Nat.cast_sub hi',dist_comm] at h
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi'))]
  have hRep := finiteOrigin_clipped_spine_leaf_dist_representative_le_one t R
    (finiteOriginIndexedSpineVertex t k) hLeaf
  change dist (point k) (finiteLeafHorocycleRepresentative t (finiteOriginIndexedSpineVertex t k).val) ≤ 1 at hRep
  change (finiteOriginIndexedSpineVertex t k).val = a at hAddress
  rw [hAddress] at hRep
  have hQuot (v w : ℍ) : dist (π v) (π w) ≤ dist v w :=
    WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le R.cusps.lift.group _ _
  change dist q (π rep) ≤ _
  calc
    _ ≤ dist q (π (point i.val)) + (dist (π (point i.val)) (π (point k)) + dist (π (point k)) (π rep)) := by
      exact (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ (finiteOriginUnitCuspDepth F t (P • b)+A) + ((2*(H:ℝ)+5)*A+1) :=
      add_le_add (hBase.trans (add_le_add le_rfl hOne))
        (add_le_add ((hQuot _ _).trans (hWalk.trans (mul_le_mul_of_nonneg_right hSteps hA)))
          ((hQuot _ _).trans hRep))
    _ = _ := by dsimp only [A]; ring

end WP.V5.Brownian.BC
