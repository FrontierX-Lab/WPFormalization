import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpineWalk

/-! The original leaf times select the corresponding clipped endpoints
of that same actual visit sequence, including its old root endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation

/-- Every original opposite contour leaf time is the exact integer
position of that labelled physical leaf's clipped vertex. -/
theorem finiteOriginIndexedSpine_original_leaf_time
    (t : StrictFiniteTree 0) (n : ℕ) (i : Fin (n+1)) :
    let D := (finiteContourOppositeVisits t.val).length
    ∃ k ≤ D, (D:ℝ)*(actualOppositeContourLeafTimes n t i:ℝ) = (k:ℝ) ∧
      (finiteOriginIndexedSpineVertex t k).val = finitePhysicalLeafAddressAt t i ∧
      IsLeaf (.inl t.val) (finiteOriginIndexedSpineVertex t k) := by
  intro D
  obtain ⟨v,hv,hAddress⟩ := finitePhysicalLeafAddressAt_leaf t i
  cases hLeaf : finitePhysicalLeafAddressAt t i with
  | none =>
    have hTime : (actualOppositeContourLeafTimes n t i:ℝ) = 1 := by
      simp [actualOppositeContourLeafTimes,hLeaf,finiteContourLeafVisitTime]
    have hRead : (finiteOriginIndexedSpineVertex t D).val = none := by
      simp [finiteOriginIndexedSpineVertex,D,finiteOppositeVisitAt,contourVisitStartTag,
        tagParent,contourCornerTag]
    have he : finiteOriginIndexedSpineVertex t D = v := Subtype.ext (hRead.trans (hAddress.trans hLeaf).symm)
    exact ⟨D,le_rfl,by rw [hTime,mul_one],hRead,he.symm ▸ hv⟩
  | some p =>
    obtain ⟨a,ha,hTime⟩ := actualOppositeContourLeafTimes_at_entry_end n t i p hLeaf
    have hD : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finiteContourOppositeVisits_length_pos t.val).ne'
    have hVisit : finiteOppositeVisitAt t.val a.val = (p,true) := by
      unfold finiteOppositeVisitAt
      rw [List.getElem?_eq_getElem a.isLt,Option.getD_some]
      exact ha
    have hTerm := finiteOppositeVisitAt_mem a.isLt
    obtain ⟨u,w,hU,hW,_⟩ := finiteOrigin_actual_contour_address_side_pair t
      (finiteOppositeVisitAt t.val a.val).1
      (finiteContourOppositeVisits_valid_address t.val _ hTerm)
    have hRead := (finiteOriginIndexedSpineVertex_at_visit t a.isLt u w hU hW).2
    rw [hVisit] at hRead hW
    simp only [ite_true] at hRead
    have hwv : w = v := Subtype.ext (hW.trans (hAddress.trans hLeaf).symm)
    have hk : (D:ℝ)*(actualOppositeContourLeafTimes n t i:ℝ) = ((a.val+1:ℕ):ℝ) := by
      rw [hTime,Nat.cast_add,Nat.cast_one]
      change (D:ℝ)*(((a.val:ℝ)+1)/D) = (a.val:ℝ)+1
      field_simp [hD]
    refine ⟨a.val+1,a.isLt,hk,?_,?_⟩
    · rw [hRead,hwv,hAddress,hLeaf]
    · rwa [hRead,hwv]

/-- The clipped spine point and the Borel representative of the same
labelled unit horocycle differ by at most its circumference. The
bound holds even in the chosen common original atlas lift. -/
theorem finiteOrigin_clipped_spine_leaf_dist_representative_le_one (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (hv : IsLeaf (.inl t.val) v) :
    dist (finiteOriginClippedSpinePoint t R v) (finiteLeafHorocycleRepresentative t v.val) ≤ 1 := by
  rw [finiteOriginClippedSpinePoint_leaf t R v hv,finiteLeafHorocycleRepresentative,
    ←actual_chart_eq_chartAt R.geometry.atlas v,(isometry_smul ℍ (R.geometry.atlas.chart v)).dist_eq]
  have h := horizontal_dist_le 1 1 (by norm_num) (1/2) 0
  have hU : horizontal 1 1 (by norm_num) (1/2) = (⟨⟨1/2,1⟩,by norm_num⟩ : ℍ) := by
    apply UpperHalfPlane.ext_re_im <;> norm_num [horizontal]
  have hI : horizontal 1 1 (by norm_num) 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> norm_num [horizontal]
  rw [hU,hI] at h
  exact h.trans (by norm_num [Real.dist_eq])

end WP.V5.Brownian.BC
