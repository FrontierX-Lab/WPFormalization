import Papers.WP.Proof.Geometry.ActualFilledNormal.ActualCuspChartTransport
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame

/-! The transported stock cap has a genuine partial homeomorphism on the
original filled surfaces. Its cap center and actual stock tensor are preserved. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.CuspEuclideanArea

private def phaseLinearIsometry (d : ℂ) (hd : ‖d‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ ℂ d (norm_ne_zero_iff.mp (hd ▸ one_ne_zero))).restrictScalars ℝ
  norm_map' z := by
    change ‖d*z‖ = ‖z‖
    rw [norm_mul,hd,one_mul]

private def stockSlIsometry (a : SL(2,ℝ)) : ℍ ≃ᵢ ℍ where
  toEquiv := ⟨fun z => a • z,fun z => a⁻¹ • z,inv_smul_smul a,smul_inv_smul a⟩
  isometry_toFun := isometry_smul ℍ a

section ActualClasses
variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Genuine open map of corresponding actual stock disks, including their
original added cusp centers, built in the actual filled charts. -/
def classStockCuspMap (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    OpenPartialHomeomorph (FilledPoint Γ) (FilledPoint Δ) :=
  ((centerFilledChart Γ c).trans
    L.toIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).trans
      (centerFilledChart Δ d).symm

theorem classStockCuspMap_source (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (classStockCuspMap Γ Δ c d L).source = (centerFilledChart Γ c).source := by
  let A := centerFilledChart Γ c
  let B := centerFilledChart Δ d
  change ((A.trans L.toIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).trans B.symm).source = A.source
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  ext x
  constructor
  · intro hx
    exact hx.1.1
  · intro hx
    refine ⟨⟨hx,Set.mem_univ _⟩,?_⟩
    change L (A x) ∈ B.target
    have hAx := A.map_source hx
    rw [show A.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _] at hAx
    rw [show B.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _]
    change ‖L (A x)‖ < _
    rwa [L.norm_map]

theorem classStockCuspMap_target (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (classStockCuspMap Γ Δ c d L).target = (centerFilledChart Δ d).source := by
  let A := centerFilledChart Γ c
  let B := centerFilledChart Δ d
  change ((A.trans L.toIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).trans B.symm).target = B.source
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target]
  ext y
  change (y ∈ B.source ∧ B y ∈ (univ : Set ℂ) ∧ L.symm (B y) ∈ A.target) ↔ y ∈ B.source
  refine ⟨And.left,fun hy => ⟨hy,Set.mem_univ _,?_⟩⟩
  have h := B.map_source hy
  rw [show B.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _] at h
  rw [show A.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _]
  change ‖L.symm (B y)‖ < _
  rwa [L.symm.norm_map]

theorem classStockCuspMap_chart_apply (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) (x : FilledPoint Γ)
    (hx : x ∈ (centerFilledChart Γ c).source) :
    centerFilledChart Δ d (classStockCuspMap Γ Δ c d L x) =
      L (centerFilledChart Γ c x) := by
  let A := centerFilledChart Γ c
  let B := centerFilledChart Δ d
  change B (B.symm (L (A x))) = _
  apply B.right_inv
  have hAx := A.map_source hx
  rw [show A.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _] at hAx
  rw [show B.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _]
  change ‖L (A x)‖ < _
  rwa [L.norm_map]

/-- Upon matching the original primitive deck, the original old lift
extends over the original stock cap by a rotation or reflection.
The procedure works on either finite or infinite complete surfaces. -/
theorem class_stock_cusp_map_of_matched_primitive
    (E : ℍ ≃ᵢ ℍ) (c : ParabolicCuspClass Γ) (d : ParabolicCuspClass Δ)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ)
    (ha : Quotient.mk (parabolicCuspSetoid Γ) a = c)
    (hb : Quotient.mk (parabolicCuspSetoid Δ) b = d)
    (hDeck : ∀ z : ℍ, E (a.val • z) = b.val • E z) :
    ∃ (g : Γ) (h : Δ) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
      let Q := (h : SL(2,ℝ)) * classUnitFrame Δ d
      let e := classStockCuspMap Γ Δ c d L
      (∀ z : ℍ, (Q⁻¹ • E z).im = (P⁻¹ • z).im) ∧
      (∀ z : ℍ, dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * (P⁻¹ • z).im))) ∧
      (∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im →
        e (oldPoint Γ (OrbitSurface.projection Γ z)) =
          oldPoint Δ (OrbitSurface.projection Δ (E z))) ∧
      ∀ w : ℂ, centerWeight (L w) = centerWeight w := by
  obtain ⟨g,σ,hσ,hP⟩ := group_parabolic_unit_frame Γ c a ha
  obtain ⟨h,τ,hτ,hQ⟩ := group_parabolic_unit_frame Δ d b hb
  let P := (g : SL(2,ℝ)) * classUnitFrame Γ c
  let Q := (h : SL(2,ℝ)) * classUnitFrame Δ d
  let F := ((stockSlIsometry P).trans E).trans (stockSlIsometry Q).symm
  have hF (w : ℍ) : F w = Q⁻¹ • E (P • w) := rfl
  have hQ' (w : ℍ) : Q⁻¹ • (b.val • w) = τ +ᵥ (Q⁻¹ • w) := by
    have hh := hQ (Q⁻¹ • w)
    change b.val • (Q • (Q⁻¹ • w)) = Q • (τ +ᵥ (Q⁻¹ • w)) at hh
    rw [smul_inv_smul] at hh
    rw [hh,inv_smul_smul]
  have hTrans (w : ℍ) : F (σ +ᵥ w) = τ +ᵥ F w := by
    rw [hF,hF,← show a.val • (P • w) = P • (σ +ᵥ w) from hP w,hDeck,hQ']
  have hFH (z : ℍ) : F (P⁻¹ • z) = Q⁻¹ • E z := by rw [hF,smul_inv_smul]
  have hHeight (z : ℍ) : (Q⁻¹ • E z).im = (P⁻¹ • z).im := by
    rw [← hFH]
    exact (normal_cusp_lift_coordinates F σ τ hσ hτ hTrans (P⁻¹ • z)).1
  have hDisp (z : ℍ) : dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * (P⁻¹ • z).im)) := by
    have hAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let w := P⁻¹ • z
    have hw : P • w = z := smul_inv_smul _ _
    rw [← hw,show a.val • (P • w) = P • (σ +ᵥ w) from hP w,
      (isometry_smul ℍ P).dist_eq,horizontal_displacement,hAbs,inv_smul_smul]
  obtain ⟨u,hu,hDisk⟩ := normal_cusp_lift_disk_coordinates F σ τ hσ hτ hTrans
  obtain ⟨L,hL⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : ℍ,
      expDisk (Q⁻¹ • E z : ℍ) = L (expDisk (P⁻¹ • z : ℍ)) := by
    rcases hDisk with hdirect | hreflect
    · refine ⟨phaseLinearIsometry u hu,fun z => ?_⟩
      rw [← hFH]
      exact hdirect (P⁻¹ • z)
    · refine ⟨Complex.conjLIE.trans (phaseLinearIsometry u hu),fun z => ?_⟩
      rw [← hFH]
      exact hreflect (P⁻¹ • z)
  refine ⟨g,h,L,hHeight,hDisp,?_,fun w => original_centerWeight_eq_of_norm_eq (L.norm_map w)⟩
  intro z hz
  let x := oldPoint Γ (OrbitSurface.projection Γ z)
  let y := oldPoint Δ (OrbitSurface.projection Δ (E z))
  let e := classStockCuspMap Γ Δ c d L
  let A := centerFilledChart Γ c
  let B := centerFilledChart Δ d
  have hx : x ∈ A.source := oldPoint_mem_center_source_of_unit_height Γ c g z hz
  have hyHeight : uniformHeight fillCut < (Q⁻¹ • E z).im := by rwa [hHeight]
  have hy : y ∈ B.source := oldPoint_mem_center_source_of_unit_height Δ d h (E z) hyHeight
  change e x = y
  apply B.injOn (by
    rw [← classStockCuspMap_target Γ Δ c d L]
    exact e.map_source ((classStockCuspMap_source Γ Δ c d L).symm ▸ hx)) hy
  rw [classStockCuspMap_chart_apply Γ Δ c d L x hx]
  change L (centerFilledChart Γ c x) = centerFilledChart Δ d y
  rw [class_center_coordinate_all_decks Γ c g z hz,
    class_center_coordinate_all_decks Δ d h (E z) hyHeight]
  exact (hL z).symm

end ActualClasses

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance stockFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance stockFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance stockSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance stockSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Genuine open map of corresponding actual stock disks, including their
original added cusp centers, built in the actual filled charts. -/
def actualStockCuspMap (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group) :=
  classStockCuspMap C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L

theorem actualStockCuspMap_source (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (actualStockCuspMap C D j k L).source = (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source :=
  classStockCuspMap_source C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L

theorem actualStockCuspMap_target (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    (actualStockCuspMap C D j k L).target = (centerFilledChart D.lift.group (sourceCuspEquiv D k)).source :=
  classStockCuspMap_target C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L

theorem actualStockCuspMap_chart_apply (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) (x : FilledPoint C.lift.group)
    (hx : x ∈ (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) :
    centerFilledChart D.lift.group (sourceCuspEquiv D k) (actualStockCuspMap C D j k L x) =
      L (centerFilledChart C.lift.group (sourceCuspEquiv C j) x) :=
  classStockCuspMap_chart_apply C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L x hx

/-- The marked old lift determines the genuine local stock cap map. The map
agrees with the old projection at every point in its source horoball and
preserves the actual original radial metric factor including the center. -/
theorem actual_stock_cusp_map_of_matched_primitive
    (E : ℍ ≃ᵢ ℍ) (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (a : primitiveParabolics C.lift.group) (b : primitiveParabolics D.lift.group)
    (ha : Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j)
    (hb : Quotient.mk (parabolicCuspSetoid D.lift.group) b = sourceCuspEquiv D k)
    (hDeck : ∀ z : ℍ, E (a.val • z) = b.val • E z) :
    ∃ (g : C.lift.group) (h : D.lift.group) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      let P := (g : SL(2,ℝ)) * C.atlas.scaling j
      let Q := (h : SL(2,ℝ)) * D.atlas.scaling k
      let e := actualStockCuspMap C D j k L
      (∀ z : ℍ, (Q⁻¹ • E z).im = (P⁻¹ • z).im) ∧
      (∀ z : ℍ, dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * (P⁻¹ • z).im))) ∧
      (∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im →
        e (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
          oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E z))) ∧
      ∀ w : ℂ, centerWeight (L w) = centerWeight w := by
  obtain ⟨g,h,d,hd,hHeight,hDisp,hFormula⟩ := actual_cusp_chart_transport_of_matched_primitive C D E j k a b ha hb hDeck
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  let Q := (h : SL(2,ℝ)) * D.atlas.scaling k
  let A := centerFilledChart C.lift.group (sourceCuspEquiv C j)
  let B := centerFilledChart D.lift.group (sourceCuspEquiv D k)
  have hex : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : ℍ, uniformHeight fillCut < (P⁻¹ • z).im →
      B (oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E z))) =
        L (A (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z))) := by
    rcases hFormula with hdirect | hreflect
    · exact ⟨phaseLinearIsometry d hd,hdirect⟩
    · exact ⟨Complex.conjLIE.trans (phaseLinearIsometry d hd),hreflect⟩
  obtain ⟨L,hL⟩ := hex
  refine ⟨g,h,L,hHeight,hDisp,?_,fun w => original_centerWeight_eq_of_norm_eq (L.norm_map w)⟩
  intro z hz
  let x := oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)
  let y := oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E z))
  let e := actualStockCuspMap C D j k L
  have hx : x ∈ A.source := by
    apply (oldPoint_mem_center_source_iff _ _ _).mpr
    rw [range_classDiskMap,sourceCuspEquiv_region]
    let w := (g : SL(2,ℝ))⁻¹ • z
    refine ⟨w,?_,OrbitSurface.projection_smul C.lift.group g⁻¹ z⟩
    apply (WP.Geometry.HyperbolicDirichlet.mem_displacementRegion_iff_actual_height
      (C.atlas.scaling j) (C.atlas.generator j) 1 fillCut fillCut_pos (generator_signed_frame C j) w).mpr
    simpa only [WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight,abs_one,uniformHeight,
      P,w,mul_inv_rev,mul_smul] using hz
  have hy : y ∈ B.source := by
    apply (oldPoint_mem_center_source_iff _ _ _).mpr
    rw [range_classDiskMap,sourceCuspEquiv_region]
    let w := (h : SL(2,ℝ))⁻¹ • E z
    refine ⟨w,?_,OrbitSurface.projection_smul D.lift.group h⁻¹ (E z)⟩
    apply (WP.Geometry.HyperbolicDirichlet.mem_displacementRegion_iff_actual_height
      (D.atlas.scaling k) (D.atlas.generator k) 1 fillCut fillCut_pos (generator_signed_frame D k) w).mpr
    have hh : uniformHeight fillCut < (Q⁻¹ • E z).im := by rwa [hHeight z]
    simpa only [WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight,abs_one,uniformHeight,
      Q,w,mul_inv_rev,mul_smul] using hh
  change e x = y
  apply B.injOn (by
    rw [← actualStockCuspMap_target C D j k L]
    exact e.map_source ((actualStockCuspMap_source C D j k L).symm ▸ hx)) hy
  exact (actualStockCuspMap_chart_apply C D j k L x hx).trans (hL z hz).symm

end WP.V5.Spectral.ActualFilledNormal
