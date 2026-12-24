import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberCover
import Papers.WP.Proof.Geometry.CuspOpeningLeafClosure

/-! The prescribed O.2 functions agree across all the actual paired
sides of the common positive opening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.V5.Spectral.PlanarCutoffs

/-- The original test function on the retained old portion of the
chamber, the literal O.2 interpolation on the added wedge, and the
constant value on the opened funnel. -/
def actualOpeningChamberCutoff (Δ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Δ → ℝ)
    (d Y : ℝ) (z : ℍ) : ℝ :=
  if z ∈ openingTargetHalfDisk d then normalizedOpeningLeafCutoff Δ φ d Y (z.re,z.im)
  else 1

private theorem old_projection_invariant_of_foldHom {t : FiniteTree} (R : FiniteRealization t)
    (w : FreeGroup (OpeningFoldIndex t)) (z : ℍ) :
    OrbitSurface.projection R.cusps.lift.group (openingFoldHom R.geometry.atlas 0 w • z) =
      OrbitSurface.projection R.cusps.lift.group z := by
  let D := R.geometry.atlas
  let Γ := actualGroup D R.geometry.holonomy
  let l := R.cusps.lift
  have hDeck : openingFoldHom D 0 w ∈ Γ.val.group := by
    change openingFoldHom D 0 w ∈ holonomyGroup D
    rw [←openingFoldGroup_zero_eq_old_holonomy D]
    exact ⟨w,rfl⟩
  let a : Deck Γ := ⟨openingFoldHom D 0 w,hDeck⟩
  let g := l.equivalence.symm a
  have he : openingFoldHom D 0 w • z = g • z := by
    change _ = ((g:l.group):SL(2,ℝ)) • z
    rw [←mk_smul,l.projects]
    change _ = (l.equivalence (l.equivalence.symm a):PSL2) • z
    rw [MulEquiv.apply_symm_apply]
  rw [he,OrbitSurface.projection_smul]

/-- The old normalized unit period acts on the same actual old
quotient even when the chosen coherent SL lift uses the other sign. -/
theorem actual_old_opening_chamber_projection_period {t : FiniteTree} (R : FiniteRealization t)
    (z : ℍ) :
    OrbitSurface.projection R.cusps.lift.group (openingMatrix 0 • z) =
      OrbitSurface.projection R.cusps.lift.group z := by
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  simpa only [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,v,ite_true,mk_smul] using
    old_projection_invariant_of_foldHom R (FreeGroup.of v) z

private theorem old_projection_invariant_of_nonroot_pairing {t : FiniteTree} (R : FiniteRealization t)
    (d : ℝ) (v : OpeningFoldIndex t) (hv : v.val ≠ rootVertex _) (s : Bool) (z : ℍ) :
    OrbitSurface.projection R.cusps.lift.group (openingFoldLetter R.geometry.atlas d (v,s) • z) =
      OrbitSurface.projection R.cusps.lift.group z := by
  cases s
  · simpa only [map_inv,openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,
      openingFoldLetter,ite_eq_right hv,Bool.false_eq_true,ite_false] using
      old_projection_invariant_of_foldHom R (FreeGroup.of v)⁻¹ z
  · simpa only [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,
      openingFoldLetter,ite_eq_right hv,ite_true] using
      old_projection_invariant_of_foldHom R (FreeGroup.of v) z

theorem actual_chamber_root_sides {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} {z : ℍ} (h : z ∈ openingPhysicalChamber D d) :
    z.re ≤ 1 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re := by
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  have hr := (mem_openingPhysicalChamber_iff D d z).mp h v true
  have hl := (mem_openingPhysicalChamber_iff D d z).mp h v false
  change ¬1 < z.re at hr
  change ¬d*(z.re^2+z.im^2)+z.re < 0 at hl
  exact ⟨not_lt.mp hr,not_lt.mp hl⟩

theorem opening_half_disk_circle_iff {d : ℝ} (hd : 0 < d) (z : ℍ) :
    z ∈ openingTargetHalfDisk d ↔ (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2 := by
  change d*(z.re^2+z.im^2-z.re)-1 ≤ 0 ↔ _
  rw [openingAxisRadius_sq hd]
  constructor
  · intro h
    have h' : z.re^2+z.im^2-z.re ≤ 1/d := (le_div_iff₀ hd).mpr (by nlinarith only [h])
    nlinarith only [h']
  · intro h
    have h' : z.re^2+z.im^2-z.re ≤ 1/d := by nlinarith only [h]
    have hm := (le_div_iff₀ hd).mp h'
    nlinarith only [hm]

private theorem actual_opening_nonroot_frontier_below_target_half_disk {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (v : OpeningFoldIndex t) (hv : v.val ≠ rootVertex _) (s : Bool) {z : ℍ}
    (hz : z ∈ frontier (openingFoldExterior D d v s)) :
    z ∈ openingTargetHalfDisk d ∧ 0 < z.re := by
  have hC : Continuous (fun w : ℍ => w.re^2+w.im^2) := by fun_prop
  have hB : z.re^2+z.im^2 ≤ z.re := closure_minimal
    (fun _ hw => (opening_other_exterior_under_old_root D d hv s hw).1.le)
    (isClosed_le hC UpperHalfPlane.continuous_re) hz.1
  constructor
  · change d*(z.re^2+z.im^2-z.re)-1 ≤ 0
    have h := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hB)
    linarith only [h]
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)).trans_le hB

private theorem opening_paired_point_on_other_side {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (d : ℝ) (v : OpeningFoldIndex t) (s : Bool)
    (z : ℍ) (hz : z ∈ frontier (openingFoldExterior D d v (!s))) :
    openingFoldLetter D d (v,s) • z ∈ frontier (openingFoldExterior D d v s) := by
  let w := openingFoldLetter D d (v,s) • z
  have hEz : z ∉ openingFoldExterior D d v (!s) := by
    intro h
    exact hz.2 ((isOpen_openingFoldExterior D d v (!s)).interior_eq.symm ▸ h)
  have hwC : w ∈ closure (openingFoldExterior D d v s) := by
    by_contra h
    have hBack := (opening_fold_exterior_pairing_mem_complement D d v s w).mpr h
    rw [opening_fold_letter_opposite_inverse] at hBack
    simp only [w,inv_smul_smul] at hBack
    exact hEz hBack
  have hwE : w ∉ openingFoldExterior D d v s := by
    intro h
    have hComp := (opening_fold_exterior_pairing_mem_complement D d v (!s) z).mp
      (by simpa only [Bool.not_not] using h)
    exact hComp hz.1
  exact ⟨hwC,fun h => hwE (interior_subset h)⟩

private theorem opening_curved_frontier_score_zero {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (d : ℝ) (v : OpeningFoldIndex t) (hv : v.val = rootVertex _)
    {z : ℍ} (hz : z ∈ frontier (openingFoldExterior D d v false)) :
    d*(z.re^2+z.im^2)+z.re = 0 := by
  let f (z : ℍ) := d*(z.re^2+z.im^2)+z.re
  have hC : Continuous f := by fun_prop
  have hE : openingFoldExterior D d v false = {z | f z < 0} := by
    rw [openingFoldExterior,ite_eq_left hv]
    rfl
  rw [hE] at hz
  have h : f z ≤ 0 := closure_minimal (fun z hz => (show f z < 0 from hz).le)
    (isClosed_le hC continuous_const) hz.1
  have h' : 0 ≤ f z := not_lt.mp (fun hlt => hz.2 ((isOpen_lt hC continuous_const).interior_eq.symm ▸ hlt))
  exact le_antisymm h h'

private theorem curved_rib_inside_axis_is_near_branch {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) {z : ℍ} (hz : z ∈ openingTargetHalfDisk d)
    (hRib : d*(z.re^2+z.im^2)+z.re = 0) :
    z.re = -wedgeWidth d z.im ∧ d*z.im ≤ 1/4 := by
  have hCircle := (opening_half_disk_circle_iff hd z).mp hz
  have hR := openingAxisRadius_pos hd
  have hy := (sq_le_sq₀ z.im_pos.le hR.le).mp (by nlinarith only [hCircle,sq_nonneg (z.re-1/2)])
  have hdy := (mul_le_mul_of_nonneg_left hy hd.le).trans hDR
  let w := wedgeWidth d z.im
  have hW := wedgeWidth_circle hd z.im_pos.le hdy
  have hD := (seam_denominator_bounds hd z.im_pos.le hdy).1
  have hx : 1/2-openingAxisRadius d ≤ z.re := by
    have habs := (sq_le_sq₀ (abs_nonneg (z.re-1/2)) hR.le).mp (by
      rw [sq_abs]
      nlinarith only [hCircle,sq_nonneg z.im])
    linarith only [(abs_le.mp habs).1]
  have hFactor : 0 < 1+d*(z.re-w) := by
    change 7/8 ≤ 1-d*w at hD
    have hh := mul_le_mul_of_nonneg_left hx hd.le
    nlinarith only [hh,hDR,hD,hd]
  have he : d*(z.re^2+z.im^2)+z.re = (z.re+w)*(1+d*(z.re-w)) := by
    change d*(w^2+z.im^2) = w at hW
    linear_combination hW
  rw [he] at hRib
  exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hRib).resolve_right hFactor.ne'),hdy⟩

private theorem actual_opening_curved_to_vertical_cutoff {t : FiniteTree}
    (R : FiniteRealization t) (φ : OrbitSurface R.cusps.lift.group → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace R.cusps.lift.group φ) y = 1)
    (z : ℍ) (hz : d*(z.re^2+z.im^2)+z.re = 0) :
    actualOpeningChamberCutoff R.cusps.lift.group φ d Y z =
      actualOpeningChamberCutoff R.cusps.lift.group φ d Y (openingMatrix d • z) := by
  let Δ := R.cusps.lift.group
  have hHalf : openingMatrix d • z ∈ openingTargetHalfDisk d ↔ z ∈ openingTargetHalfDisk d :=
    opening_target_pairing_preserves_half_disk d z
  by_cases hC : z ∈ openingTargetHalfDisk d
  · have hC' := hHalf.mpr hC
    obtain ⟨hx,hdy⟩ := curved_rib_inside_axis_is_near_branch hd hDR hC hz
    have hW : 0 < wedgeWidth d z.im :=
      (mul_pos hd (sq_pos_of_pos z.im_pos)).trans_le (wedgeWidth_bounds hd z.im_pos.le hdy).1
    have hX : z.re < 0 := hx ▸ neg_lt_zero.mpr hW
    let y := z.im
    let zL := openingRailPoint (-wedgeWidth d y) y z.im_pos
    let zR := openingRailPoint 1 (seamHeight d y)
      (z.im_pos.trans_le (seamHeight_bounds hd z.im_pos.le hdy).1)
    have hzL : z = zL := UpperHalfPlane.ext_re_im hx rfl
    obtain ⟨_,hVal,hMap⟩ := original_cutoff_matches_opening_seams_of_period Δ
      (actual_old_opening_chamber_projection_period R) φ hd z.im_pos hdy
    have hzR : openingMatrix d • z = zR := hzL ▸ hMap
    have hRight : 0 ≤ (openingMatrix d • z).re := by rw [hzR]; exact zero_le_one
    unfold actualOpeningChamberCutoff normalizedOpeningLeafCutoff
    rw [ite_eq_left hC,ite_eq_left hC',ite_eq_right (not_le.mpr hX),ite_eq_left hRight,
      original_opening_wedge_cutoff_eq_interpolation hd _ hTrace z.im_pos hdy,
      old_opening_plane_lift_projection,hx,hzR]
    exact hVal
  · simp only [actualOpeningChamberCutoff,ite_eq_right hC,ite_eq_right (mt hHalf.mp hC)]

/-- Exact equality of the prescribed O.2 cutoff across every literal
paired side of the actual common chamber. The unchanged folds act
on the same old cutoff. The target fold uses the physical seam
height even below the plateau. -/
theorem actual_opening_chamber_cutoff_eq_on_paired_sides {t : FiniteTree}
    (R : FiniteRealization t) (φ : OrbitSurface R.cusps.lift.group → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace R.cusps.lift.group φ) y = 1)
    (v : OpeningFoldIndex t) (s : Bool) (z : ℍ)
    (hz : z ∈ frontier (openingFoldExterior R.geometry.atlas d v (!s))) :
    actualOpeningChamberCutoff R.cusps.lift.group φ d Y z =
      actualOpeningChamberCutoff R.cusps.lift.group φ d Y (openingFoldLetter R.geometry.atlas d (v,s) • z) := by
  let D := R.geometry.atlas
  let Δ := R.cusps.lift.group
  let w := openingFoldLetter D d (v,s) • z
  have hw := opening_paired_point_on_other_side D d v s z hz
  by_cases hv : v.val = rootVertex _
  · cases s
    · have hw' : w = (openingMatrix d)⁻¹ • z := by
        simp only [w,openingFoldLetter,openingFoldGenerator,ite_eq_left hv,Bool.false_eq_true,ite_false,
          ←QuotientGroup.mk_inv,mk_smul]
      have hz' : openingMatrix d • w = z := by rw [hw',smul_inv_smul]
      have h := actual_opening_curved_to_vertical_cutoff R φ hd hDR hTrace w
        (opening_curved_frontier_score_zero D d v hv hw)
      rw [hz'] at h
      exact h.symm
    · have hw' : w = openingMatrix d • z := by
        simp only [w,openingFoldLetter,openingFoldGenerator,ite_eq_left hv,ite_true,mk_smul]
      rw [show openingFoldLetter D d (v,true) • z = w from rfl,hw']
      exact actual_opening_curved_to_vertical_cutoff R φ hd hDR hTrace z
        (opening_curved_frontier_score_zero D d v hv hz)
  · obtain ⟨hzC,hx⟩ := actual_opening_nonroot_frontier_below_target_half_disk D hd v hv (!s) hz
    obtain ⟨hwC,hx'⟩ := actual_opening_nonroot_frontier_below_target_half_disk D hd v hv s hw
    change w ∈ openingTargetHalfDisk d at hwC
    change 0 < w.re at hx'
    change actualOpeningChamberCutoff Δ φ d Y z = actualOpeningChamberCutoff Δ φ d Y w
    simp only [actualOpeningChamberCutoff,normalizedOpeningLeafCutoff,ite_eq_left hzC,ite_eq_left hwC,
      ite_eq_left hx.le,ite_eq_left hx'.le,old_opening_plane_lift_projection]
    exact congrArg φ (old_projection_invariant_of_nonroot_pairing R d v hv s z).symm

/-- All closed representatives of a point of the actual opened
surface carry the same original O.2 value. -/
theorem actual_opening_chamber_cutoff_eq_on_deck_fibres {t : FiniteTree}
    (R : FiniteRealization t) (φ : OrbitSurface R.cusps.lift.group → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace R.cusps.lift.group φ) y = 1)
    {z w : ℍ} (hz : z ∈ openingPhysicalChamber R.geometry.atlas d)
    (hw : w ∈ openingPhysicalChamber R.geometry.atlas d)
    (hEq : OrbitSurface.projection (openingFoldCoherentLift R.geometry.atlas d hd.le).group z =
      OrbitSurface.projection (openingFoldCoherentLift R.geometry.atlas d hd.le).group w) :
    actualOpeningChamberCutoff R.cusps.lift.group φ d Y z =
      actualOpeningChamberCutoff R.cusps.lift.group φ d Y w := by
  rcases actual_opening_closed_chamber_representatives_eq_or_paired R.geometry.atlas hd hz hw hEq with
    he|⟨v,s,he,rfl⟩
  · rw [he]
  · exact actual_opening_chamber_cutoff_eq_on_paired_sides R φ hd hDR hTrace v s z he


/-- Retained old points use their original cutoff value on the
unchanged piece of the same developing chart. -/
theorem actual_opening_chamber_cutoff_on_retained_old (Δ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Δ → ℝ) {d Y : ℝ} {z : ℍ} (hz : z ∈ openingTargetHalfDisk d) (hx : 0 ≤ z.re) :
    actualOpeningChamberCutoff Δ φ d Y z = φ (OrbitSurface.projection Δ z) := by
  simp only [actualOpeningChamberCutoff,normalizedOpeningLeafCutoff,ite_eq_left hz,ite_eq_left hx,
    old_opening_plane_lift_projection]

/-- The complete closed negative part of the retained positive chamber
is precisely contained in the physical closed near wedge. -/
theorem actual_opening_chamber_negative_core_in_closed_wedge {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    {z : ℍ} (hz : z ∈ openingPhysicalChamber D d) (hC : z ∈ openingTargetHalfDisk d) (hX : z.re ≤ 0) :
    (z.re,z.im) ∈ openingClosedRetainedWedge d := by
  have he := closed_opening_wedge_eq_physical_axis_clip hd hDR
  have h : z ∈ {z : ℍ | z.re ≤ 0 ∧ 0 ≤ d*(z.re^2+z.im^2)+z.re ∧
        (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2} :=
    ⟨hX,(actual_chamber_root_sides D hz).2,(opening_half_disk_circle_iff hd z).mp hC⟩
  change z ∈ (fun z : ℍ => (z.re,z.im)) ⁻¹' openingClosedRetainedWedge d
  exact he.symm ▸ h

/-- The added wedge uses its original physical interpolation, including
the common zero rail of the unchanged piece. -/
theorem actual_opening_chamber_cutoff_on_closed_wedge (Δ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Δ → ℝ) {d Y : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace Δ φ) y = 1) {z : ℍ}
    (hC : z ∈ openingTargetHalfDisk d) (hW : (z.re,z.im) ∈ openingClosedRetainedWedge d) :
    actualOpeningChamberCutoff Δ φ d Y z =
      originalOpeningWedgeCutoff d Y (logOpeningTrace (oldQuotientRailTrace Δ φ)) (z.re,z.im) := by
  by_cases hX : 0 ≤ z.re
  · have hx : z.re = 0 := hW.2.1.2.antisymm hX
    have hdy := (mul_le_mul_of_nonneg_left hW.1.2 hd.le).trans hDR
    have hz : openingRailPoint 0 z.im z.im_pos = z := UpperHalfPlane.ext_re_im hx.symm rfl
    rw [actual_opening_chamber_cutoff_on_retained_old Δ φ hC hX,
      original_opening_wedge_cutoff_eq_interpolation hd _ hTrace z.im_pos hdy,hx]
    rw [(wedgeInterpolation_seams hd z.im_pos hdy _).1,oldQuotientRailTrace_left Δ φ z.im_pos,hz]
  · simp only [actualOpeningChamberCutoff,normalizedOpeningLeafCutoff,ite_eq_left hC,ite_eq_right hX]

/-- The prescribed chamber formula already equals the constant funnel
value on the whole actual clipped waist. -/
theorem actual_opening_chamber_cutoff_eq_one_on_waist {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (Δ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Δ → ℝ)
    {d Y : ℝ} (hd : 0 < d) (hY : Y < openingRibHeight d)
    (hAll : ∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
      φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1)
    {z : ℍ} (hz : z ∈ openingPhysicalChamber D d)
    (hzAx : z ∈ axisSet (QuotientGroup.mk (openingMatrix d))) :
    actualOpeningChamberCutoff Δ φ d Y z = 1 := by
  obtain ⟨hRight,hLeft⟩ := actual_chamber_root_sides D hz
  have hAx := (opening_target_axis_eq_semicircle hd z).mp hzAx
  have hC := (opening_half_disk_circle_iff hd z).mpr hAx.le
  have hHigh := hY.le.trans (opening_closed_leaf_boundary_height hd z hRight hLeft hAx)
  unfold actualOpeningChamberCutoff normalizedOpeningLeafCutoff
  rw [ite_eq_left hC]
  split_ifs with hx
  · rw [old_opening_plane_lift_projection]
    exact hAll z.im hHigh z.im_pos z.re
  · exact ite_eq_left hHigh

end WP.V5.Brownian.BC.OpeningHead
