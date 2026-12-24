import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRedRadius
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourEdgeLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSingleContourPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalDistance

/-! Control the actual origin period in the minimum-label gauge,
using the genuine red clock and the entire one-period area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped unitInterval UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

/-- Any common lower bound for every actual edge label controls the
period in that label gauge by the entire original hyperbolic area.
This is the finite width estimate needed for the origin in (73). -/
theorem original_finite_origin_log_width_of_edge_label_lower
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (m : ℝ) (hLabel : ∀ k : Fin (finiteContourOppositeVisits t.val).length,
      m ≤ actualOppositeContourEdgeLabel t k.val) :
    Real.log (finiteOriginPeriod t (F.realize t))+m/2 ≤ Real.log (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
  let R := F.realize t
  let P := finiteOriginUnitFrame t R
  let L := finiteOriginPeriod t R
  let h := Real.exp (-m/2)/L
  have hL : 0 < L := by
    let := R.verticesFinite
    let := Fintype.ofFinite (Vertex (.inl t.val))
    exact inv_pos.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num))
      (OriginLevelDictionary.actual_finiteOriginScale_positive t))
  have hh : 0 < h := div_pos (Real.exp_pos _) hL
  obtain ⟨f,_,hStart,_,hRows⟩ := original_finiteOrigin_indexed_directed_red_visits F
  let D := (finiteContourOppositeVisits t.val).length
  let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
  have hX : StrictMono x := strictMono_liftContourAbscissas _
  have hx₀ : x 0 = 0 := by
    change finiteOriginIndexedVisitPhase f t 0 = 0
    rw [finiteOriginIndexedVisitPhase_initial,hStart]
  obtain ⟨rows,hxD⟩ := hRows t hN
  change x D = 1 at hxD
  have hRed (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      originRedHeight R.cusps.lift.group P y ≤ h := by
    have hex : ∃ j : ℕ, y ≤ x j := ⟨D,hy.2.le.trans_eq hxD.symm⟩
    let j := Nat.find hex
    have hjD : j ≤ D := Nat.find_min' hex (hy.2.le.trans_eq hxD.symm)
    have hjY : y ≤ x j := Nat.find_spec hex
    have hj : 0 < j := by
      by_contra! hJ
      have he : j = 0 := Nat.eq_zero_of_le_zero hJ
      rw [he,hx₀] at hjY
      exact hy.1.not_ge hjY
    let k : Fin D := ⟨j-1,by omega⟩
    have hk : k.val+1 = j := Nat.sub_add_cancel (Nat.succ_le_of_lt hj)
    have hXY : x k.val < y := lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
    have hYX : y ≤ x (k.val+1) := hk.symm ▸ hjY
    have hArc := (rows k).closed_window_red_height_le_label hN (hX (Nat.lt_succ_self _)) y
      ⟨hXY.le,hYX⟩
    have hChild := (rows k).child_label_eq_edge_label
    change originRedHeight R.cusps.lift.group P y ≤
      Real.exp (-incomingLabel (.inl t.val) (rows k).child/2)/L at hArc
    rw [hChild] at hArc
    have hE : -(actualOppositeContourEdgeLabel t k.val)/2 ≤ -m/2 := by linarith only [hLabel k]
    exact hArc.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hE) hL.le)
  have hArea := finiteOrigin_horizontal_width_le_actual_area F t 0 1 h le_rfl le_rfl hh hRed
  change (1-0)/h ≤ _ at hArea
  rw [sub_zero] at hArea
  have hExp : 1/h = L*Real.exp (m/2) := by
    dsimp only [h]
    rw [div_div_eq_mul_div,one_mul,div_eq_mul_inv,←Real.exp_neg]
    rw [show -(-m/2) = m/2 by ring]
  rw [hExp] at hArea
  have hUpper := Real.log_le_log (mul_pos hL (Real.exp_pos _)) hArea
  rw [Real.log_mul hL.ne' (Real.exp_pos _).ne',Real.log_exp] at hUpper
  exact hUpper

end WP.V5.Brownian.BC
