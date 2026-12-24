import Papers.WP.Proof.Geometry.ActualFilledNormal.ActualStockCuspMap

/-! The local stock cap map is onto every original physical horocycle at
matching height. In particular the whole seam suffices to identify the label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Task2.CriticalMoving

section ArbitraryArea
variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The actual old quotient point in its normalized physical class frame. -/
def groupHeightPoint (c : ParabolicCuspClass Γ) (θ : ℝ) (y : {y : ℝ // 0 < y}) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (classUnitFrame Γ c • Cusps.upperPoint θ y)

/-- The complete normalized old horocycle on the original filled carrier. -/
def groupFilledHeightCircle (c : ParabolicCuspClass Γ) (y : {y : ℝ // 0 < y}) : Set (FilledPoint Γ) :=
  range (fun θ : ℝ => oldPoint Γ (groupHeightPoint Γ c θ y))

theorem groupFilledHeightCircle_subset_stock (c : ParabolicCuspClass Γ)
    (y : {y : ℝ // 0 < y}) (hy : uniformHeight fillCut < y.val) :
    groupFilledHeightCircle Γ c y ⊆ (centerFilledChart Γ c).source := by
  rintro _ ⟨θ,rfl⟩
  apply oldPoint_mem_center_source_of_unit_height Γ c 1
  rw [Subgroup.coe_one,one_mul,inv_smul_smul]
  simpa only [show (Cusps.upperPoint θ y).im = y.val by simp [Cusps.upperPoint]] using hy

theorem groupFilledHeightCircle_disjoint {c d : ParabolicCuspClass Γ} (hne : c ≠ d)
    (y : {y : ℝ // 0 < y}) (hy : uniformHeight fillCut < y.val) :
    Disjoint (groupFilledHeightCircle Γ c y) (groupFilledHeightCircle Γ d y) := by
  have hd := centerChart_ranges_disjoint Γ c d hne
  rw [← centerFilledChart_source,← centerFilledChart_source] at hd
  exact hd.mono (groupFilledHeightCircle_subset_stock Γ c y hy)
    (groupFilledHeightCircle_subset_stock Γ d y hy)

theorem group_old_point_of_deck_frame_at_height (c : ParabolicCuspClass Γ)
    (g : Γ) (z : ℍ) (y : {y : ℝ // 0 < y})
    (hy : ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • z).im = y) :
    oldPoint Γ (OrbitSurface.projection Γ z) ∈ groupFilledHeightCircle Γ c y := by
  let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
  let w := P⁻¹ • z
  have hPoint : Cusps.upperPoint w.re y = w := by
    apply UpperHalfPlane.ext
    change (w.re : ℂ) + (y.val : ℂ) * Complex.I = (w : ℂ)
    rw [← hy]
    exact Complex.re_add_im (w : ℂ)
  refine ⟨w.re,congrArg (oldPoint Γ) ?_⟩
  unfold groupHeightPoint
  rw [hPoint,← show P • w = z from smul_inv_smul _ _]
  rw [show P • w = g • (classUnitFrame Γ c • w) from mul_smul (g : SL(2,ℝ)) (classUnitFrame Γ c) w,
    OrbitSurface.projection_smul]

/-- For the same actual chart map and the same physical parabolic-frame
match, every original height circle is carried bijectively onto its mate. -/
theorem class_stock_map_image_height_circle (E : ℍ ≃ᵢ ℍ) (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ)
    (g : Γ) (h : Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
    let Q := (h : SL(2,ℝ)) * classUnitFrame Δ d
    let e := classStockCuspMap Γ Δ c d L
    (∀ z : ℍ, (Q⁻¹ • E z).im = (P⁻¹ • z).im) →
    (∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im →
      e (oldPoint Γ (OrbitSurface.projection Γ z)) =
        oldPoint Δ (OrbitSurface.projection Δ (E z))) →
    ∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
    e '' groupFilledHeightCircle Γ c y = groupFilledHeightCircle Δ d y := by
  intro P Q e hHeight hStock y hy
  ext x
  constructor
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    let z := P • Cusps.upperPoint θ y
    have hz : (P⁻¹ • z).im = y.val := by
      dsimp only [z]
      rw [inv_smul_smul]
      change ((θ:ℂ)+(y.val:ℂ)*Complex.I).im = y.val
      simp
    have hSource : groupHeightPoint Γ c θ y = OrbitSurface.projection Γ z := by
      unfold groupHeightPoint
      rw [show z = g • (classUnitFrame Γ c • Cusps.upperPoint θ y) from
        mul_smul (g : SL(2,ℝ)) (classUnitFrame Γ c) _,OrbitSurface.projection_smul]
    change e (oldPoint Γ (groupHeightPoint Γ c θ y)) ∈ _
    rw [hSource,hStock z (by rwa [hz])]
    exact group_old_point_of_deck_frame_at_height Δ d h (E z) y ((hHeight z).trans hz)
  · rintro ⟨θ,rfl⟩
    let z := E.symm (Q • Cusps.upperPoint θ y)
    have hEz : E z = Q • Cusps.upperPoint θ y := E.apply_symm_apply _
    have hz : (P⁻¹ • z).im = y.val := by
      rw [← hHeight z,hEz,inv_smul_smul]
      change ((θ:ℂ)+(y.val:ℂ)*Complex.I).im = y.val
      simp
    refine ⟨oldPoint Γ (OrbitSurface.projection Γ z),
      group_old_point_of_deck_frame_at_height Γ c g z y hz,?_⟩
    rw [hStock z (by rwa [hz]),hEz]
    apply congrArg (oldPoint Δ)
    unfold groupHeightPoint
    rw [show Q • Cusps.upperPoint θ y = h • (classUnitFrame Δ d • Cusps.upperPoint θ y) from
      mul_smul (h : SL(2,ℝ)) (classUnitFrame Δ d) _,OrbitSurface.projection_smul]

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance heightFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance heightFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance heightSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance heightSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The actual labelled old horocycle, inside the actual filled carrier. -/
def filledHeightCircle (j : Fin C.atlas.count) (y : {y : ℝ // 0 < y}) : Set (FilledPoint C.lift.group) :=
  range (fun θ : ℝ => oldPoint C.lift.group (heightPoint C j θ y))

theorem filledHeightCircle_subset_stock_chart (j : Fin C.atlas.count)
    (y : {y : ℝ // 0 < y}) (hy : uniformHeight fillCut < y.val) :
    filledHeightCircle C j y ⊆ (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
  rintro _ ⟨θ,rfl⟩
  change oldPoint C.lift.group (heightPoint C j θ y) ∈ _
  apply (oldPoint_mem_center_source_iff _ _ _).mpr
  rw [range_classDiskMap,sourceCuspEquiv_region]
  unfold heightPoint
  refine ⟨C.atlas.scaling j • Cusps.upperPoint θ y,?_,rfl⟩
  apply (WP.Geometry.HyperbolicDirichlet.mem_displacementRegion_iff_actual_height
    (C.atlas.scaling j) (C.atlas.generator j) 1 fillCut fillCut_pos (generator_signed_frame C j) _).mpr
  rw [inv_smul_smul]
  change WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight 1 fillCut <
    ((θ:ℂ)+(y.val:ℂ)*Complex.I).im
  simpa [WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight,uniformHeight] using hy

/-- The full old stock height circles of distinct actual cusp labels are
physically disjoint in the original filled carrier. -/
theorem filledHeightCircle_disjoint (j k : Fin C.atlas.count) (hjk : j ≠ k)
    (y : {y : ℝ // 0 < y}) (hy : uniformHeight fillCut < y.val) :
    Disjoint (filledHeightCircle C j y) (filledHeightCircle C k y) := by
  have hne := (sourceCuspEquiv C).injective.ne hjk
  have hd := centerChart_ranges_disjoint C.lift.group _ _ hne
  rw [← centerFilledChart_source,← centerFilledChart_source] at hd
  exact hd.mono (filledHeightCircle_subset_stock_chart C j y hy) (filledHeightCircle_subset_stock_chart C k y hy)

theorem old_point_of_deck_frame_at_height (j : Fin C.atlas.count)
    (g : C.lift.group) (z : ℍ) (y : {y : ℝ // 0 < y})
    (hy : ((((g : SL(2,ℝ)) * C.atlas.scaling j)⁻¹) • z).im = y) :
    oldPoint C.lift.group (OrbitSurface.projection C.lift.group z) ∈ filledHeightCircle C j y := by
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  let w := P⁻¹ • z
  have hPoint : Cusps.upperPoint w.re y = w := by
    apply UpperHalfPlane.ext
    change (w.re : ℂ) + (y.val : ℂ) * Complex.I = (w : ℂ)
    rw [← hy]
    exact Complex.re_add_im (w : ℂ)
  refine ⟨w.re,congrArg (oldPoint C.lift.group) ?_⟩
  unfold heightPoint
  rw [hPoint,← show P • w = z from smul_inv_smul _ _]
  rw [show P • w = g • (C.atlas.scaling j • w) from mul_smul (g : SL(2,ℝ)) (C.atlas.scaling j) w,
    OrbitSurface.projection_smul]

/-- For the same actual chart map and the same physical parabolic-frame
match, every original height circle is carried bijectively onto its mate. -/
theorem actual_stock_map_image_height_circle (E : ℍ ≃ᵢ ℍ) (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (g : C.lift.group) (h : D.lift.group) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    let P := (g : SL(2,ℝ)) * C.atlas.scaling j
    let Q := (h : SL(2,ℝ)) * D.atlas.scaling k
    let e := actualStockCuspMap C D j k L
    (∀ z : ℍ, (Q⁻¹ • E z).im = (P⁻¹ • z).im) →
    (∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im →
      e (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
        oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E z))) →
    ∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
    e '' filledHeightCircle C j y = filledHeightCircle D k y := by
  intro P Q e hHeight hStock y hy
  ext x
  constructor
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    let z := P • Cusps.upperPoint θ y
    have hz : (P⁻¹ • z).im = y.val := by
      dsimp only [z]
      rw [inv_smul_smul]
      change ((θ:ℂ)+(y.val:ℂ)*Complex.I).im = y.val
      simp
    have hSource : heightPoint C j θ y = OrbitSurface.projection C.lift.group z := by
      unfold heightPoint
      rw [show z = g • (C.atlas.scaling j • Cusps.upperPoint θ y) from
        mul_smul (g : SL(2,ℝ)) (C.atlas.scaling j) _,OrbitSurface.projection_smul]
    change e (oldPoint C.lift.group (heightPoint C j θ y)) ∈ _
    rw [hSource,hStock z (by rwa [hz])]
    exact old_point_of_deck_frame_at_height D k h (E z) y ((hHeight z).trans hz)
  · rintro ⟨θ,rfl⟩
    let z := E.symm (Q • Cusps.upperPoint θ y)
    have hEz : E z = Q • Cusps.upperPoint θ y := E.apply_symm_apply _
    have hz : (P⁻¹ • z).im = y.val := by
      rw [← hHeight z,hEz,inv_smul_smul]
      change ((θ:ℂ)+(y.val:ℂ)*Complex.I).im = y.val
      simp
    refine ⟨oldPoint C.lift.group (OrbitSurface.projection C.lift.group z),
      old_point_of_deck_frame_at_height C j g z y hz,?_⟩
    rw [hStock z (by rwa [hz]),hEz]
    apply congrArg (oldPoint D.lift.group)
    unfold heightPoint
    rw [show Q • Cusps.upperPoint θ y = h • (D.atlas.scaling k • Cusps.upperPoint θ y) from
      mul_smul (h : SL(2,ℝ)) (D.atlas.scaling k) _,OrbitSurface.projection_smul]

end WP.V5.Spectral.ActualFilledNormal
