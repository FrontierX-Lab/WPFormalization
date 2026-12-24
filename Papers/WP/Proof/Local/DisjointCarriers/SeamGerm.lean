import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffHalfplanes
import Papers.WP.Proof.Geometry.ConvexDomainMetricBoundaryGerms

/-! The specified PSL sewing map matches the actual closed halfball
charts on two prescribed positive geodesic cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.FiniteCut

private theorem positive_cuff_frame_local {C : Set ℍ} (hC : IsClosed C)
    (hConv : GeodesicallyConvex C) (hReg : LocallyGeodesicBoundary C) {o : ℍ} (ho : o ∈ interior C)
    (P : SL(2,ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (hSide : ∀ z ∈ C, 0 ≤ (P⁻¹ • z).re) {x : ℍ} (hx : x ∈ range (conjugateAxis P)) :
    ∃ r > (0:ℝ), ∀ y ∈ ball x r, y ∈ C ↔ 0 ≤ (P⁻¹ • y).re := by
  obtain ⟨R,a,ha,hxR,hR,_,_,_,hLocal⟩ :=
    exists_actual_boundary_halfplane_germ C o hC hConv ho hReg x (hP hx)
  have hSame : range (conjugateAxis R) = range (conjugateAxis P) :=
    boundaryLine_eq_of_meet C hReg R P hR hP ⟨x,hxR,hx⟩
  have hPo : 0 < (P⁻¹ • o).re := by
    apply lt_of_le_of_ne (hSide o (interior_subset ho))
    intro h
    exact (hP ((frame_axis_iff P o).mpr h.symm)).2 ho
  have hRo : (R⁻¹ • o).re ≠ 0 := fun h => (hR ((frame_axis_iff R o).mpr h)).2 ho
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage continuous_klein).mem_nhds
    (show x ∈ klein ⁻¹' ball (klein x) a from mem_ball_self ha))
  refine ⟨r,hr,fun y hy => ?_⟩
  have hm : y ∈ C ↔ klein y ∈ klein '' C :=
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨z,hz,he⟩ => klein_injective he ▸ hz⟩
  rw [hm, hLocal (klein y) (hSub hy), orientedAxis_halfspace]
  rcases lt_or_gt_of_ne hRo with hneg | hpos
  · let T := R * Classification.quarterTurn
    have hTR : range (conjugateAxis T) = range (conjugateAxis R) :=
      WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn R
    have hTurn (z : ℍ) : (T⁻¹ • z).re < 0 ↔ 0 < (R⁻¹ • z).re := by
      have h00 : Classification.quarterTurn⁻¹ 0 0 = 0 := by rw [Classification.quarterTurn_inv_val]; rfl
      have h11 : Classification.quarterTurn⁻¹ 1 1 = 0 := by rw [Classification.quarterTurn_inv_val]; rfl
      obtain ⟨h,hp⟩ := antidiagonal_re Classification.quarterTurn⁻¹ h00 h11 (R⁻¹ • z)
      rw [show T⁻¹ • z = Classification.quarterTurn⁻¹ • (R⁻¹ • z) by simp only [T,mul_inv_rev,mul_smul],h]
      rw [div_lt_iff₀ hp,zero_mul,neg_lt_zero]
    have hTo : 0 < (T⁻¹ • o).re := by
      simpa only [T,mul_inv_rev,mul_smul] using quarterTurn_inv_positive (R⁻¹ • o) hneg
    have hAff := (boundaryAffine_neg_iff R o).mpr hneg
    simp only [frameHalfspace, decide_eq_true hAff, ↓reduceIte, mem_ofPred_eq]
    simpa only [not_lt] using (not_congr (hTurn y)).symm.trans
      (not_congr (same_axis_positive_negative_iff T P (hTR.trans hSame) o hTo hPo y))
  · have hAff : ¬ boundaryAxisAffine R (klein o) < 0 :=
      fun h => hpos.not_gt ((boundaryAffine_neg_iff R o).mp h)
    simp only [frameHalfspace, decide_eq_false hAff, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
    simpa only [not_lt] using not_congr (same_axis_positive_negative_iff R P hSame o hpos hPo y)

/-- Every point on the named seam lies in the interior of the union of
both original cores in the same physical coordinate, at the prescribed
real twist. No topology of the generated deck group is needed. -/
theorem actual_matched_cuff_interior_union {C D : Set ℍ}
    (hC : IsClosed C) (hD : IsClosed D)
    (hConvC : GeodesicallyConvex C) (hConvD : GeodesicallyConvex D)
    (hRegC : LocallyGeodesicBoundary C) (hRegD : LocallyGeodesicBoundary D)
    (hIntC : (interior C).Nonempty) (hIntD : (interior D).Nonempty)
    (P Q : SL(2,ℝ)) (g : PSL2) (τ : ℝ)
    (hP : range (conjugateAxis P) ⊆ frontier C) (hQ : range (conjugateAxis Q) ⊆ frontier D)
    (hS : ∀ t, g • conjugateAxis P t = conjugateAxis Q (τ-t))
    (hPC : ∀ z ∈ C, 0 ≤ (P⁻¹ • z).re) (hQD : ∀ z ∈ D, 0 ≤ (Q⁻¹ • z).re)
    (hCross : ∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) :
    range (conjugateAxis Q) ⊆ interior ((Homeomorph.smul g) '' C ∪ D) := by
  obtain ⟨oC,hoC⟩ := hIntC
  obtain ⟨oD,hoD⟩ := hIntD
  rintro x ⟨t,rfl⟩
  let y := conjugateAxis P (τ-t)
  have hEq : g • y = conjugateAxis Q t := by rw [show y = conjugateAxis P (τ-t) from rfl,hS,sub_sub_cancel]
  obtain ⟨a,ha,hA⟩ := positive_cuff_frame_local hC hConvC hRegC hoC P hP (hPC) (mem_range_self (τ-t))
  obtain ⟨b,hb,hB⟩ := positive_cuff_frame_local hD hConvD hRegD hoD Q hQ (hQD) (mem_range_self t)
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min a b,lt_min ha hb,fun z hz => ?_⟩
  have hzD : z ∈ ball (conjugateAxis Q t) b := ball_subset_ball (min_le_right _ _) hz
  by_cases hSide : 0 ≤ (Q⁻¹ • z).re
  · exact Or.inr ((hB z hzD).mpr hSide)
  · let w := g⁻¹ • z
    have hw : g • w = z := smul_inv_smul g z
    have hNear : w ∈ ball y a := by
      apply mem_ball.mpr
      have hg := (isometry_smul ℍ g).dist_eq w y
      rw [hw,hEq] at hg
      exact hg ▸ mem_ball.mp (ball_subset_ball (min_le_left _ _) hz)
    have hIn : 0 < (P⁻¹ • w).re := (hCross w).mpr (hw.symm ▸ lt_of_not_ge hSide)
    exact Or.inl ⟨w,(hA w hNear).mpr hIn.le,hw⟩

end WP.V5.Stage1.DisjointCarriers
