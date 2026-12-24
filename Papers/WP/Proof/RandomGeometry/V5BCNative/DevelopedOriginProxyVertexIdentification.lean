import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpineLeaf
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourNearestLeafGap

/-! The finite repeated-vertex estimate behind BC Proposition 42 uses
one shared physical clipped point on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Brownian WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

/-- From an exact visit of a physical vertex, reach the representative
of the actual nearest leaf with the logarithmic length times the true
number of intervening visit steps. -/
theorem finiteOrigin_clipped_vertex_dist_nearest_leaf
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ×ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (s : I) (i : ℕ) (hi : i ≤ (finiteContourOppositeVisits t.val).length)
    (hI : ((finiteContourOppositeVisits t.val).length:ℝ)*(s:ℝ) = i) :
    let R := F.realize t
    let _D := (finiteContourOppositeVisits t.val).length
    let cut := finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t i)
    let times := actualOppositeContourLeafTimes t.val.1.numLeaves t
    let rep := finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t (nearestLeafIndex times s))
    let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
    dist cut rep ≤ (2*(H:ℝ)+4)*(2*Real.log (Real.pi/ε))+1 := by
  intro R D cut times rep H
  let A := 2*Real.log (Real.pi/ε)
  let pt (k : ℕ) := finiteOriginClippedSpinePoint t R (finiteOriginIndexedSpineVertex t k)
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hA : 0 ≤ A := by
    have h := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles 0 1 (by omega) hD
    change dist (pt 0) (pt 1) ≤ ((1-0:ℕ):ℝ)*A at h
    simpa only [Nat.sub_zero,Nat.cast_one,one_mul] using dist_nonneg.trans h
  obtain ⟨k,hk,hTime,hAddress,hLeaf⟩ :=
    finiteOriginIndexedSpine_original_leaf_time t t.val.1.numLeaves (nearestLeafIndex times s)
  have hGap := actualOppositeContour_nearestLeaf_step_bound t s
  change (D:ℝ)*|(s:ℝ)-(times (nearestLeafIndex times s):ℝ)| ≤ 2*(H:ℝ)+4 at hGap
  change (D:ℝ)*(times (nearestLeafIndex times s):ℝ) = (k:ℝ) at hTime
  rw [←abs_of_nonneg (show 0 ≤ (D:ℝ) by positivity),←abs_mul,mul_sub,hI,hTime] at hGap
  have hStep : dist cut (pt k) ≤ |(i:ℝ)-(k:ℝ)| * A := by
    change dist (pt i) (pt k) ≤ _
    rcases le_total i k with h | h
    · have hd := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles i k h hk
      change dist (pt i) (pt k) ≤ ((k-i:ℕ):ℝ)*A at hd
      rw [Nat.cast_sub h] at hd
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact hd
    · have hd := finiteOriginIndexedSpine_dist_le_contour_steps F t hN ε hε hAngles k i h hi
      change dist (pt k) (pt i) ≤ ((i-k:ℕ):ℝ)*A at hd
      rw [Nat.cast_sub h,dist_comm] at hd
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have hRep := finiteOrigin_clipped_spine_leaf_dist_representative_le_one t R
    (finiteOriginIndexedSpineVertex t k) hLeaf
  change dist (pt k) (finiteLeafHorocycleRepresentative t (finiteOriginIndexedSpineVertex t k).val) ≤ 1 at hRep
  rw [hAddress] at hRep
  exact (dist_triangle cut (pt k) rep).trans
    (add_le_add (hStep.trans (mul_le_mul_of_nonneg_right hGap hA)) hRep)

/-- The actual original proxy between two contour visits of one vertex
has a negligible finite path bound on the small-angle and branch events.
The compact reference point is the very same sewn vertex in both visits. -/
theorem actualFiniteContourProxyDistance_same_vertex_le
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ×ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (s u : I) (i j : ℕ) (hi : i ≤ (finiteContourOppositeVisits t.val).length)
    (hj : j ≤ (finiteContourOppositeVisits t.val).length)
    (hI : ((finiteContourOppositeVisits t.val).length:ℝ)*(s:ℝ) = i)
    (hJ : ((finiteContourOppositeVisits t.val).length:ℝ)*(u:ℝ) = j)
    (hSame : finiteOriginIndexedSpineVertex t i = finiteOriginIndexedSpineVertex t j) :
    let N := t.val.1.numLeaves
    let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
    actualFiniteContourProxyDistance F N t (unitInterval.symm s) (unitInterval.symm u) ≤
      2*((2*(H:ℝ)+4)*(2*Real.log (Real.pi/ε))+1) := by
  intro N H
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
  let : IsCancelSMul l.group ℍ := WP.V5.Stage1.CoherentLift.classicalLift_free _ Γ.property.2
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let p (v : I) := actualFiniteContourLeaf N t (unitInterval.symm v)
  let cut := finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t i)
  let X := actualFiniteContourHorocycle F N t (unitInterval.symm s)
  let Y := actualFiniteContourHorocycle F N t (unitInterval.symm u)
  have hRep (w : I) : p w = finiteLeafHorocycleRepresentative t
      (finitePhysicalLeafAddressAt t (nearestLeafIndex (actualOppositeContourLeafTimes N t) w)) := by
    have h := nearestLeafIndex_opposite_clock (actualFiniteContourLeafTimes N t) (unitInterval.symm w)
    change nearestLeafIndex (actualOppositeContourLeafTimes N t) (unitInterval.symm (unitInterval.symm w)) =
      nearestLeafIndex (actualFiniteContourLeafTimes N t) (unitInterval.symm w) at h
    rw [unitInterval.symm_symm] at h
    unfold p actualFiniteContourLeaf
    rw [←h]
  have hs := finiteOrigin_clipped_vertex_dist_nearest_leaf F t hN ε hε hAngles s i hi hI
  have hu := finiteOrigin_clipped_vertex_dist_nearest_leaf F t hN ε hε hAngles u j hj hJ
  have hCut : finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t j) = cut := by
    change _ = finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t i)
    rw [hSame]
  change dist cut (finiteLeafHorocycleRepresentative t _) ≤ _ at hs
  change dist (finiteOriginClippedSpinePoint t (F.realize t) (finiteOriginIndexedSpineVertex t j))
    (finiteLeafHorocycleRepresentative t _) ≤ _ at hu
  rw [hCut,←hRep u] at hu
  rw [←hRep s] at hs
  let W : Set ℝ := {r | ∃ a ∈ X, ∃ b ∈ Y, r = dist a b}
  have hW : dist (q (p s)) (q (p u)) ∈ W := ⟨_,⟨0,rfl⟩,_,⟨0,rfl⟩,rfl⟩
  change sInf W ≤ _
  refine (csInf_le ⟨0,by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩ hW).trans ?_
  refine (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le l.group _ _).trans ?_
  linarith only [hs,hu,dist_triangle (p s) cut (p u),dist_comm (p s) cut]

end WP.V5.Brownian.BC
