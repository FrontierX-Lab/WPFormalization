import Papers.WP.Proof.Geometry.CuspOpeningPhysicalClip
import Papers.WP.Proof.Geometry.SemiIdealArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberAreaCover

/-! The original normalized origin frame takes the retained wedge into
a semi-ideal triangle with the same area as the removed old tip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Pointwise Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.CuspOpening WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet

private theorem opening_cos_endpoint {d : ℝ} (hd : 0 < d) :
    Real.cos (Real.arccos (1/(2*openingAxisRadius d))) =
      1/(2*openingAxisRadius d) := by
  have hR := openingAxisRadius_pos hd
  have hHalf : (1/2:ℝ) < openingAxisRadius d := by
    apply (sq_lt_sq₀ (by norm_num) hR.le).mp
    rw [openingAxisRadius_sq hd]
    linarith only [one_div_pos.mpr hd]
  apply Real.cos_arccos
  · exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hHalf])

/-- The retained wedge of the very same opened leaf, developed at the
unchanged origin, has two vertical sides at zero and d. -/
theorem origin_frame_image_native_opening_wedge {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    let R := openingAxisRadius d
    let a := Real.arccos (1/(2*R))
    (fun z : ℍ => oldOpeningOriginFrame • z) '' nativeOpeningWedge d =
      semiIdealTriangle (d/2) (d*R) a (Real.pi-a) := by
  let R := openingAxisRadius d
  let a := Real.arccos (1/(2*R))
  have hR := openingAxisRadius_pos hd
  have hCos : Real.cos a = 1/(2*R) := opening_cos_endpoint hd
  have hRight : d/2+(d*R)*Real.cos a = d := by
    rw [hCos]
    field_simp [show R ≠ 0 from hR.ne']

    ring
  have hLeft : d/2+(d*R)*Real.cos (Real.pi-a) = 0 := by
    rw [Real.cos_pi_sub,hCos]
    field_simp [show R ≠ 0 from hR.ne']

    ring
  have hRadius : (d*R)^2 = d^2/4+d := by
    rw [mul_pow,openingAxisRadius_sq hd]
    field_simp [hd.ne']
  have hMem (z : ℍ) : z ∈ nativeOpeningWedge d ↔
      oldOpeningOriginFrame • z ∈ semiIdealTriangle (d/2) (d*R) a (Real.pi-a) := by
    let w : ℍ := oldOpeningOriginFrame • z
    let Q := z.re^2+z.im^2
    have hQ : 0 < Q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    obtain ⟨hu,_,hn⟩ := root_origin_turn_form z
    have hNorm : w.re^2+w.im^2 = 1/Q := by
      rw [Complex.normSq_apply] at hn
      change w.re*w.re+w.im*w.im = 1/Q at hn
      simpa only [pow_two] using hn
    have hCoord : w.re = -z.re/Q := hu
    have hAxis : (d*R)^2 < (w.re-d/2)^2+w.im^2 ↔
        (z.re-1/2)^2+z.im^2 < R^2 := by
      rw [hRadius,show (w.re-d/2)^2+w.im^2 =
          (w.re^2+w.im^2)-d*w.re+d^2/4 by ring,hNorm,hCoord]
      have hQuot : 1/Q-d*(-z.re/Q) = (1+d*z.re)/Q := by ring
      rw [add_comm (d^2/4) d, add_lt_add_iff_right, hQuot, lt_div_iff₀ hQ,
        openingAxisRadius_sq hd, add_comm (1/4:ℝ) (1/d)]
      have hOld : (z.re-1/2)^2+z.im^2 = (Q-z.re)+1/4 := by dsimp [Q]; ring
      rw [hOld,add_lt_add_iff_right,lt_div_iff₀ hd]
      constructor <;> intro h <;> nlinarith only [h]
    rw [native_opening_wedge_eq_physical_axis_clip hd hDR]
    change (z.re < 0 ∧ 0 < d*Q+z.re ∧ (z.re-1/2)^2+z.im^2 < R^2) ↔
      (d/2+(d*R)*Real.cos (Real.pi-a) < w.re ∧
        w.re < d/2+(d*R)*Real.cos a ∧ (d*R)^2 < (w.re-d/2)^2+w.im^2)
    rw [hLeft,hRight,hAxis,hCoord,div_pos_iff_of_pos_right hQ,div_lt_iff₀ hQ]
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith only [h₁],by linarith only [h₂],h₃⟩
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (hMem z).mp hz
  · intro hw
    refine ⟨oldOpeningOriginFrame⁻¹ • w, (hMem _).mpr ?_, smul_inv_smul _ _⟩
    rwa [smul_inv_smul]

/-- The hyperbolic area of the native wedge in the unchanged origin
frame, with the actual core clipping of (O.2). -/
theorem native_opening_wedge_exact_area {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    volume (nativeOpeningWedge d) =
      ENNReal.ofReal (Real.pi-2*Real.arccos (1/(2*openingAxisRadius d))) := by
  let R := openingAxisRadius d
  let a := Real.arccos (1/(2*R))
  have hR : 0 < R := openingAxisRadius_pos hd
  have ha₀ : 0 ≤ a := Real.arccos_nonneg _
  have ha : a ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  have hImage := origin_frame_image_native_opening_wedge hd hDR
  have hVol : volume ((fun z : ℍ => oldOpeningOriginFrame • z) '' nativeOpeningWedge d) =
      volume (nativeOpeningWedge d) := by
    change volume ((Matrix.SpecialLinearGroup.mapGL ℝ oldOpeningOriginFrame) •
      nativeOpeningWedge d) = _
    exact measure_smul volume _ _
  rw [←hVol,hImage]
  simpa only [show Real.pi-a-a = Real.pi-2*a by ring] using
    volume_semiIdealTriangle (d/2) (d*R) a (Real.pi-a) (mul_pos hd hR) ha₀
      (by linarith only [ha]) (sub_le_self _ ha₀)

/-- The strict region cut off from the original normalized cusp strip
by the same boundary axis used in the opened quotient. -/
def oldOpeningRemovedTip (d : ℝ) : Set ℍ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ openingAxisRadius d^2 < (z.re-1/2)^2+z.im^2}

private theorem old_opening_removed_tip_eq_semiIdealTriangle {d : ℝ} (hd : 0 < d) :
    let R := openingAxisRadius d
    let a := Real.arccos (1/(2*R))
    oldOpeningRemovedTip d = semiIdealTriangle (1/2) R a (Real.pi-a) := by
  let R := openingAxisRadius d
  let a := Real.arccos (1/(2*R))
  have hR : 0 < R := openingAxisRadius_pos hd
  have hCos : Real.cos a = 1/(2*R) := opening_cos_endpoint hd
  have hRight : 1/2+R*Real.cos a = 1 := by
    rw [hCos]
    field_simp [hR.ne']
    norm_num
  have hLeft : 1/2+R*Real.cos (Real.pi-a) = 0 := by
    rw [Real.cos_pi_sub,hCos]
    field_simp [hR.ne']
    norm_num
  change oldOpeningRemovedTip d = semiIdealTriangle (1/2) R a (Real.pi-a)
  ext z
  change _ ↔ (1/2+R*Real.cos (Real.pi-a) < z.re ∧
    z.re < 1/2+R*Real.cos a ∧ R^2 < (z.re-1/2)^2+z.im^2)
  rw [hLeft,hRight]
  rfl

/-- The two genuine local regions exchanged by cutting at the physical
axis have equal Poincare area, before taking their quotient projections. -/
theorem native_opening_wedge_area_eq_removed_tip {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    volume (nativeOpeningWedge d) = volume (oldOpeningRemovedTip d) := by
  let R := openingAxisRadius d
  let a := Real.arccos (1/(2*R))
  have hR : 0 < R := openingAxisRadius_pos hd
  have ha₀ : 0 ≤ a := Real.arccos_nonneg _
  have ha : a ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  rw [native_opening_wedge_exact_area hd hDR,old_opening_removed_tip_eq_semiIdealTriangle hd]
  simpa only [show Real.pi-a-a = Real.pi-2*a by ring] using
    (volume_semiIdealTriangle (1/2) R a (Real.pi-a) (openingAxisRadius_pos hd) ha₀
      (by linarith only [ha]) (sub_le_self _ ha₀)).symm

/-- The removed old tip lies strictly above the lowest point of the
opened waist, hence above the original cutoff height as well. -/
theorem old_opening_removed_tip_above_rib {d : ℝ} (hd : 0 < d) {z : ℍ}
    (hz : z ∈ oldOpeningRemovedTip d) : openingRibHeight d < z.im := by
  obtain ⟨hx₀,hx₁,hAxis⟩ := hz
  rw [openingAxisRadius_sq hd] at hAxis
  have hY : 1/d < z.im^2 := by
    have hProd : 0 < z.re*(1-z.re) := mul_pos hx₀ (sub_pos.mpr hx₁)
    nlinarith only [hAxis,hProd]
  apply (sq_lt_sq₀ (openingRibHeight_pos hd).le z.im_pos.le).mp
  rw [openingRibHeight_sq hd]
  refine (one_div_le_one_div_of_le hd ?_).trans_lt hY
  have hOne : (1:ℝ) ≤ (1+d)^2 := by nlinarith only [sq_nonneg d,hd]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hd.le

private theorem isOpen_oldOpeningRemovedTip (d : ℝ) : IsOpen (oldOpeningRemovedTip d) := by
  have hCircle : Continuous (fun z : ℍ => (z.re-1/2)^2+z.im^2) :=
    ((UpperHalfPlane.continuous_re.sub continuous_const).pow 2).add
      (UpperHalfPlane.continuous_im.pow 2)
  exact (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
      (isOpen_lt continuous_const hCircle))

private theorem old_opening_tip_disjoint_exteriors {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (hRib : 1 < openingRibHeight d) (v : OpeningFoldIndex t) (s : Bool) :
    Disjoint (oldOpeningRemovedTip d) (openingFoldExterior D 0 v s) := by
  apply disjoint_left.mpr
  intro z hz he
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv] at he
    cases s
    · change (0:ℝ)*(z.re^2+z.im^2)+z.re < 0 at he
      linarith only [he,hz.1]
    · exact (not_lt_of_ge hz.2.1.le) he
  · have hzIm := hRib.trans (old_opening_removed_tip_above_rib hd hz)
    have hImSq := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) z.im_pos.le).mpr hzIm
    have hOld := (opening_other_exterior_under_old_root D 0 hv s he).1
    nlinarith only [hImSq,hOld,sq_nonneg z.re,hz.2.1]

/-- The literal tip lost from the old original surface and the retained
piece gained in the same actual positive opening have equal area.
Neither projection counts multiple points of its own piece. -/
theorem actual_opening_projected_wedge_area_eq_removed_tip
    {t : FiniteTree} (R : FiniteRealization t) {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) (hRib : 1 < openingRibHeight d) :
    let D := R.geometry.atlas
    let Δ := R.cusps.lift.group
    letI := R.cusps.discrete
    letI := R.cusps.free
    let Γ := openingFoldSurfaceGroup D d hd.le
    let l := openingFoldCoherentLift D d hd.le
    letI : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
    letI : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    letI : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
    OrbitSurface.area l.group (OrbitSurface.projection l.group '' nativeOpeningWedge d) =
      OrbitSurface.area Δ (OrbitSurface.projection Δ '' oldOpeningRemovedTip d) := by
  let D := R.geometry.atlas
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  change OrbitSurface.area l.group (OrbitSurface.projection l.group '' nativeOpeningWedge d) =
    OrbitSurface.area Δ (OrbitSurface.projection Δ '' oldOpeningRemovedTip d)
  have hInj := (original_and_opened_projection_injOn_common_chamber R hd.le
    (isOpen_oldOpeningRemovedTip d) (old_opening_tip_disjoint_exteriors D hd hRib)).1
  rw [OrbitSurface.area_image l.group (isOpen_nativeOpeningWedge d).measurableSet
    (native_opening_wedge_projection_injOn D hd hDR),
    OrbitSurface.area_image Δ (isOpen_oldOpeningRemovedTip d).measurableSet hInj]
  exact native_opening_wedge_area_eq_removed_tip hd hDR

private theorem old_opening_tip_disjoint_projected_retained {t : FiniteTree}
    (R : FiniteRealization t) {d : ℝ} (hd : 0 < d) (hRib : 1 < openingRibHeight d) :
    Disjoint
      (OrbitSurface.projection R.cusps.lift.group '' actualOpeningOldInterior R.geometry.atlas d)
      (OrbitSurface.projection R.cusps.lift.group '' oldOpeningRemovedTip d) := by
  let D := R.geometry.atlas
  let S := actualOpeningOldInterior D d
  let T := oldOpeningRemovedTip d
  have hOld (z : ℍ) (hz : z ∈ S) : z ∈ openingPhysicalChamber D 0 := by
    have h := show z ∈ actualOpeningBaseDomain D d .old from interior_subset hz
    rw [original_chamber_eq_nonnegative_part_of_opening D hd.le]
    exact ⟨h.1.1,h.2⟩
  have hInj : InjOn (OrbitSurface.projection R.cusps.lift.group) (S ∪ T) := by
    apply (original_and_opened_projection_injOn_common_chamber R hd.le
      (isOpen_interior.union (isOpen_oldOpeningRemovedTip d)) ?_).1
    intro v s
    apply disjoint_left.mpr
    intro z hz he
    rcases hz with h|h
    · exact ((mem_openingPhysicalChamber_iff D 0 z).mp (hOld z h) v s) he
    · exact (disjoint_left.mp (old_opening_tip_disjoint_exteriors D hd hRib v s)) h he
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have he' := hInj (Or.inl hz) (Or.inr hw) he.symm
  subst w
  have hRetained := show z ∈ actualOpeningBaseDomain D d .old from interior_subset hz
  exact (not_lt_of_ge ((opening_half_disk_circle_iff hd z).mp hRetained.1.2)) hw.2.2

/-- The actual support comparison in (O.2) can charge the wedge to
the discarded old tip, where the old test function is already one. -/
theorem actual_opening_retained_support_area_le
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d Y : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) (hY : 1 < Y) (hYrib : Y < openingRibHeight d) :
    let D := R.geometry.atlas
    let Δ := R.cusps.lift.group
    let _ := R.cusps.discrete
    let _ := R.cusps.free
    let Γ := openingFoldSurfaceGroup D d hd.le
    let l := openingFoldCoherentLift D d hd.le
    let _ := native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ := lift_discrete (Deck Γ) l
    let _ := lift_free (Deck Γ) l
    let π₀ := OrbitSurface.projection Δ
    let π := OrbitSurface.projection l.group
    ∀ (φ : OrbitSurface Δ → ℝ) (ψ : OrbitSurface l.group → ℝ), Continuous φ →
      (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ), φ (π₀ (openingRailPoint x y hy)) = 1) →
      (∀ z ∈ actualOpeningOldInterior D d, ψ (π z) = φ (π₀ z)) →
      OrbitSurface.area l.group ((π '' CoreCover.coreDomain (Deck Γ)) ∩ support ψ) ≤
        OrbitSurface.area Δ (support φ) := by
  let D := R.geometry.atlas
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let π₀ := OrbitSurface.projection Δ
  let π := OrbitSurface.projection l.group
  let S := actualOpeningOldInterior D d
  let W := nativeOpeningWedge d
  let T := oldOpeningRemovedTip d
  let K := π '' CoreCover.coreDomain (Deck Γ)
  change ∀ (φ : OrbitSurface Δ → ℝ) (ψ : OrbitSurface l.group → ℝ), Continuous φ →
    (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ), φ (π₀ (openingRailPoint x y hy)) = 1) →
    (∀ z ∈ S, ψ (π z) = φ (π₀ z)) →
    OrbitSurface.area l.group (K ∩ support ψ) ≤ OrbitSurface.area Δ (support φ)
  intro φ ψ hφ hHigh hSame
  have hCover : ∀ᵐ q ∂OrbitSurface.area l.group, q ∈ K ∩ support ψ →
      q ∈ ((π '' S) ∩ support ψ) ∪ π '' W := by
    filter_upwards [(actual_opening_core_ae_retained_pieces t R hd hDR).1] with q hq hK
    rcases hq hK.1 with h|h
    · exact Or.inr h
    · exact Or.inl ⟨h,hK.2⟩
  let A := S ∩ π₀ ⁻¹' support φ
  have hA : MeasurableSet A := isOpen_interior.measurableSet.inter
    (hφ.isOpen_support.measurableSet.preimage (OrbitSurface.continuous_projection Δ).measurable)
  have hOldA : π₀ '' A = (π₀ '' S) ∩ support φ := image_inter_preimage _ _ _
  have hNewA : π '' A = (π '' S) ∩ support ψ := by
    ext q
    constructor
    · rintro ⟨z,⟨hz,hzφ⟩,rfl⟩
      refine ⟨mem_image_of_mem _ hz,?_⟩
      change ψ (π z) ≠ 0
      rwa [hSame z hz]
    · rintro ⟨⟨z,hz,rfl⟩,hzψ⟩
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      change ψ (π z) ≠ 0 at hzψ
      rwa [hSame z hz] at hzψ
  have hOnce := actual_opening_old_interior_consumes_one_copy R hd
  have hOldInj : InjOn π₀ S := hOnce.1
  have hNewInj : InjOn π S := hOnce.2
  have hRetained : OrbitSurface.area l.group ((π '' S) ∩ support ψ) =
      OrbitSurface.area Δ ((π₀ '' S) ∩ support φ) := by
    rw [←hOldA,←hNewA,OrbitSurface.area_image Δ hA (hOldInj.mono inter_subset_left),
      OrbitSurface.area_image l.group hA (hNewInj.mono inter_subset_left)]
  have hTip := actual_opening_projected_wedge_area_eq_removed_tip R hd hDR (hY.trans hYrib)
  have hTipSupport : π₀ '' T ⊆ support φ := by
    rintro _ ⟨z,hz,rfl⟩
    have hy := hYrib.le.trans (old_opening_removed_tip_above_rib hd hz).le
    have h := hHigh z.im hy z.im_pos z.re
    change φ (π₀ z) = 1 at h
    change φ (π₀ z) ≠ 0
    rw [h]
    exact one_ne_zero
  have hTipMeas : MeasurableSet (π₀ '' T) :=
    ((OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap T
      (isOpen_oldOpeningRemovedTip d)).measurableSet
  have hDis : Disjoint ((π₀ '' S) ∩ support φ) (π₀ '' T) :=
    (old_opening_tip_disjoint_projected_retained R hd (hY.trans hYrib)).mono_left inter_subset_left
  calc
    _ ≤ OrbitSurface.area l.group (((π '' S) ∩ support ψ) ∪ π '' W) := measure_mono_ae hCover
    _ ≤ OrbitSurface.area l.group ((π '' S) ∩ support ψ) + OrbitSurface.area l.group (π '' W) :=
      measure_union_le _ _
    _ = OrbitSurface.area Δ (((π₀ '' S) ∩ support φ) ∪ π₀ '' T) := by
      rw [hRetained,hTip,measure_union hDis hTipMeas]
    _ ≤ OrbitSurface.area Δ (support φ) := measure_mono (union_subset inter_subset_right hTipSupport)

end WP.V5.Brownian.BC.OpeningHead
