import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualWholeWaist

/-! The physical high chamber reaches an open neighborhood of the
entire waist on the same actual positive quotient, including its
curved and straight paired seams. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

private def leftRibScore (d : ℝ) (z : ℍ) : ℝ := d*(z.re^2+z.im^2)+z.re

private theorem continuous_leftRibScore (d : ℝ) : Continuous (leftRibScore d) := by
  unfold leftRibScore
  fun_prop

/-- Above the old cutoff, we retain both the positive root's old strip
and the wedge side of its new curved pairing. -/
def openingHighChamber (d Y : ℝ) : Set ℍ :=
  {z | Y < z.im ∧ z.re ≤ 1 ∧ 0 ≤ leftRibScore d z}

private theorem axisSet_opening_re_injective {d : ℝ} (hd : 0 < d) :
    InjOn UpperHalfPlane.re (axisSet (QuotientGroup.mk (openingMatrix d))) := by
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  have ha : axisSet (QuotientGroup.mk A) = range a :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) _
      (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
  change InjOn UpperHalfPlane.re (axisSet (QuotientGroup.mk A))
  rw [ha]
  rintro _ ⟨s,rfl⟩ _ ⟨u,rfl⟩ h
  exact congrArg a (opening_axis_real_coordinate_injective hd h)

/-- The high chamber contains an open neighborhood of the original
whole waist after taking the same actual positive projection. A point
at either seam can use the image of its actual paired side. -/
theorem actual_opened_boundary_interior_projected_high_chamber
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d Y : ℝ} (hd : 0 < d)
    (hY : Y < openingRibHeight d) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let C := CoreCover.coreDomain (Deck Γ)
    OrbitSurface.projection l.group '' frontier C ⊆
      interior (OrbitSurface.projection l.group '' openingHighChamber d Y) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  let π := OrbitSurface.projection l.group
  let γ : l.group := ⟨A,opened_target_generator_in_coherent_lift D d hd.le⟩
  let V := openingHighChamber d Y
  let zL := openingRailPoint (-1/(1+d)) (openingRibHeight d) (openingRibHeight_pos hd)
  let zR := A • zL
  have hIntervalLeft : (-1/(1+d):ℝ) < 1 := by
    rw [neg_div]
    exact (neg_nonpos.mpr (by positivity)).trans_lt zero_lt_one
  have hLScore : leftRibScore d zL = 0 := by
    have hz := (opening_axis_curved_rib hd zL).mpr ⟨rfl,rfl⟩
    rw [leftRibScore,hz.2]
    field_simp [hd.ne']
    ring
  have hRx : zR.re = 1 := by
    apply sub_eq_zero.mp
    change ((openingMatrix d) • zL).re-1 = 0
    rw [opening_matrix_relative_real,show d*(zL.re^2+zL.im^2)+zL.re = 0 from hLScore,zero_div]
  have hCanonical : axisSet (QuotientGroup.mk A) = range a :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) _
      (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
  have hLax : zL ∈ range a := ((opening_axis_curved_rib hd zL).mpr ⟨rfl,rfl⟩).1
  have hRax : zR ∈ range a := by
    obtain ⟨s,hs⟩ := hLax
    refine ⟨s+translationLength A,?_⟩
    change hyperbolicAxis A hA (s+translationLength A) = A • zL
    rw [←hyperbolicAxis_translates A hA]
    exact congrArg (fun z : ℍ => A • z) hs
  have hOnAxis (z : ℍ) (hz : z ∈ range a) : leftRibScore d z = (1+d)*z.re+1 := by
    have h := (openingMatrix_axis_iff hd z).mp hz
    rw [openingAxisRadius_sq hd] at h
    have hEq : z.re^2+z.im^2-z.re = 1/d := by nlinarith only [h]
    unfold leftRibScore
    rw [show z.re^2+z.im^2 = (z.re^2+z.im^2-z.re)+z.re by ring,hEq]
    field_simp [hd.ne']
    ring
  have hRScore : 0 < leftRibScore d zR := by
    rw [hOnAxis _ hRax,hRx]
    positivity
  have hRHigh : Y < zR.im := hY.trans_le
    (opening_axis_segment_above_rib hd zR hRax ⟨hRx ▸ hIntervalLeft.le,hRx.le⟩)
  have hLHigh : Y < zL.im := hY
  have hOpen : IsOpenMap π := (OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap
  have hInv (z : ℍ) : π (A • z) = π z := OrbitSurface.projection_smul l.group γ z
  have hInv' (z : ℍ) : π (A⁻¹ • z) = π z := OrbitSurface.projection_smul l.group γ⁻¹ z
  have hHei : IsOpen {w : ℍ | Y < w.im} := isOpen_lt continuous_const UpperHalfPlane.continuous_im
  have hLeft : IsOpen {w : ℍ | w.re < 1} := isOpen_lt UpperHalfPlane.continuous_re continuous_const
  have hRib : IsOpen {w : ℍ | 0 < leftRibScore d w} := isOpen_lt continuous_const (continuous_leftRibScore d)
  have hImage {U : Set ℍ} (hU : IsOpen U) {z : ℍ} (hz : z ∈ U)
      (hSub : π '' U ⊆ π '' V) : π z ∈ interior (π '' V) :=
    interior_maximal hSub (hOpen U hU) (mem_image_of_mem _ hz)
  dsimp only
  intro q hq
  obtain ⟨z,⟨hzAx,hzY,hzx⟩,hqz⟩ :=
    actual_opened_boundary_projected_above_cutoff_on_axis t R hd hY hq
  change z ∈ axisSet (QuotientGroup.mk A) at hzAx
  have hzA : z ∈ range a := hCanonical ▸ hzAx
  have hzL := hzx.1
  have hzR := hzx.2
  change q ∈ interior (π '' V)
  rw [←hqz]
  by_cases hzReL : z.re = -1/(1+d)
  · have hzL' : z = zL := axisSet_opening_re_injective hd hzAx (hCanonical.symm ▸ hLax) hzReL
    subst z
    let U : Set ℍ := {w | Y < w.im ∧ w.re < 1 ∧ Y < (A • w).im ∧ 0 < leftRibScore d (A • w)}
    have hU : IsOpen U := hHei.inter (hLeft.inter
      ((hHei.preimage (continuous_const_smul A)).inter (hRib.preimage (continuous_const_smul A))))
    refine hImage hU ⟨hLHigh,hIntervalLeft,hRHigh,hRScore⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    change Y < w.im ∧ w.re < 1 ∧ Y < (A • w).im ∧ 0 < leftRibScore d (A • w) at hw
    by_cases h : 0 ≤ leftRibScore d w
    · exact ⟨w,⟨hw.1,hw.2.1.le,h⟩,rfl⟩
    · have hRe : (A • w).re < 1 := (opening_matrix_strict_left_side d w).mpr (lt_of_not_ge h)
      exact ⟨A • w,⟨hw.2.2.1,hRe.le,hw.2.2.2.le⟩,hInv w⟩
  · by_cases hzReR : z.re = 1
    · have hzR' : z = zR := axisSet_opening_re_injective hd hzAx (hCanonical.symm ▸ hRax) (hzReR.trans hRx.symm)
      subst z
      let U : Set ℍ := {w | Y < w.im ∧ 0 < leftRibScore d w ∧ Y < (A⁻¹ • w).im ∧ (A⁻¹ • w).re < 1}
      have hU : IsOpen U := hHei.inter (hRib.inter
        ((hHei.preimage (continuous_const_smul A⁻¹)).inter (hLeft.preimage (continuous_const_smul A⁻¹))))
      have hzU : zR ∈ U := by
        change Y < zR.im ∧ 0 < leftRibScore d zR ∧ Y < (A⁻¹ • zR).im ∧ (A⁻¹ • zR).re < 1
        rw [show A⁻¹ • zR = zL from inv_smul_smul A zL]
        exact ⟨hRHigh,hRScore,hLHigh,hIntervalLeft⟩
      refine hImage hU hzU ?_
      rintro _ ⟨w,hw,rfl⟩
      change Y < w.im ∧ 0 < leftRibScore d w ∧ Y < (A⁻¹ • w).im ∧ (A⁻¹ • w).re < 1 at hw
      by_cases h : w.re ≤ 1
      · exact ⟨w,⟨hw.1,h,hw.2.1.le⟩,rfl⟩
      · have he := (opening_matrix_strict_right_side d (A⁻¹ • w)).mp (by
          change 1 < (A • (A⁻¹ • w)).re
          rw [smul_inv_smul]
          exact lt_of_not_ge h)
        exact ⟨A⁻¹ • w,⟨hw.2.2.1,hw.2.2.2.le,he.le⟩,hInv' w⟩
    · have hLStrict : -1/(1+d) < z.re := lt_of_le_of_ne hzL (Ne.symm hzReL)
      have hRStrict : z.re < 1 := lt_of_le_of_ne hzR hzReR
      have hPos : 0 < leftRibScore d z := by
        rw [hOnAxis z hzA,←hLScore,hOnAxis zL hLax]
        have hMul := mul_lt_mul_of_pos_left (show zL.re < z.re from hLStrict)
          (show 0 < 1+d by positivity)
        linarith only [hMul]
      refine hImage (hHei.inter (hLeft.inter hRib)) ⟨hzY,hRStrict,hPos⟩ ?_
      exact image_mono fun _ hw => ⟨hw.1,hw.2.1.le,hw.2.2.le⟩

/-- Inside the true core, the high chamber consists of the old
vertical strip and the near branch of the retained opening wedge.
The other branch of the curved side lies outside the actual core. -/
theorem opening_high_core_mem_strip_or_near_wedge {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d Y : ℝ} (hd : 0 < d) (hR : d*openingAxisRadius d ≤ 1/4)
    {z : ℍ} (hC : z ∈ CoreCover.coreDomain (Deck (openingFoldSurfaceGroup D d hd.le)))
    (hHigh : z ∈ openingHighChamber d Y) :
    z.re ∈ Icc 0 1 ∨ z.re ∈ Icc (-wedgeWidth d z.im) 0 := by
  by_cases hx : 0 ≤ z.re
  · exact Or.inl ⟨hx,hHigh.2.1⟩
  right
  refine ⟨?_, (lt_of_not_ge hx).le⟩
  have hHalf := actual_opened_core_subset_target_half_disk D hd hC
  change d*(z.re^2+z.im^2-z.re)-1 ≤ 0 at hHalf
  have hInside : z.re^2+z.im^2-z.re ≤ 1/d := (le_div_iff₀ hd).mpr (by nlinarith only [hHalf])
  have hCircle : (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2 := by
    rw [openingAxisRadius_sq hd]
    nlinarith only [hInside]
  have hR₀ : 0 ≤ openingAxisRadius d := by unfold openingAxisRadius; positivity
  have hYBound : z.im ≤ openingAxisRadius d :=
    (sq_le_sq₀ z.im_pos.le hR₀).mp (by nlinarith only [hCircle,sq_nonneg (z.re-1/2)])
  have hXBound : 1/2-openingAxisRadius d ≤ z.re := by
    have h := (sq_le_sq₀ (abs_nonneg (z.re-1/2)) hR₀).mp (by
      rw [sq_abs]
      nlinarith only [hCircle,sq_nonneg z.im])
    linarith only [(abs_le.mp h).1]
  have hSmall : d*z.im ≤ 1/4 := (mul_le_mul_of_nonneg_left hYBound hd.le).trans hR
  let w := wedgeWidth d z.im
  have hWC : d*(w^2+z.im^2) = w := wedgeWidth_circle hd z.im_pos.le hSmall
  have hDen : 7/8 ≤ 1-d*w := (seam_denominator_bounds hd z.im_pos.le hSmall).1
  have hFactor : 0 < 1+d*(z.re-w) := by
    have h := mul_le_mul_of_nonneg_left hXBound hd.le
    nlinarith only [h,hR,hDen,hd]
  have he : leftRibScore d z = (z.re+w)*(1+d*(z.re-w)) := by
    unfold leftRibScore
    linear_combination hWC
  by_contra! h
  have hNeg : z.re+w < 0 := by linarith only [h]
  exact not_lt_of_ge hHigh.2.2 (he.symm ▸ mul_neg_of_neg_of_pos hNeg hFactor)

/-- The entire actual new waist has an open unit plateau whenever a
function equals one above the cutoff on the surviving strip and the
near wedge, and throughout the removed funnel. -/
theorem actual_opened_boundary_plateau_of_high_piece_values
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d Y : ℝ} (hd : 0 < d)
    (hR : d*openingAxisRadius d ≤ 1/4) (hY : Y < openingRibHeight d)
    (φ : OrbitSurface (openingFoldCoherentLift R.geometry.atlas d hd.le).group → ℝ) :
    let Γ := openingFoldSurfaceGroup R.geometry.atlas d hd.le
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    let C := CoreCover.coreDomain (Deck Γ)
    let π := OrbitSurface.projection l.group
    (∀ z ∈ C, Y < z.im → z.re ∈ Icc 0 1 → φ (π z) = 1) →
    (∀ z ∈ C, Y < z.im → z.re ∈ Icc (-wedgeWidth d z.im) 0 → φ (π z) = 1) →
    (∀ z ∉ C, φ (π z) = 1) →
      ∃ U : Set (OrbitSurface l.group), IsOpen U ∧ π '' frontier C ⊆ U ∧ EqOn φ 1 U := by
  dsimp only
  intro hStrip hWedge hFunnel
  refine ⟨interior _,isOpen_interior,
    actual_opened_boundary_interior_projected_high_chamber t R hd hY,?_⟩
  intro q hq
  obtain ⟨z,hz,rfl⟩ := interior_subset hq
  by_cases hCore : z ∈ CoreCover.coreDomain
      (Deck (openingFoldSurfaceGroup R.geometry.atlas d hd.le))
  · rcases opening_high_core_mem_strip_or_near_wedge R.geometry.atlas hd hR hCore hz with h|h
    · exact hStrip z hCore hz.1 h
    · exact hWedge z hCore hz.1 h
  · exact hFunnel z hCore

end WP.V5.Brownian.BC.OpeningHead
