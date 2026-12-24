import Papers.WP.Proof.Geometry.ActualFilledNormal.ActualStockCuspMap
import Papers.WP.Proof.Geometry.ActualFilledNormal.AtlasMetricChange

/-! The genuine single-cap map meets the exact original tensor condition of
the filled distance theorem, including at the added cusp center. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.SourceCuspFilling

section ArbitraryArea
variable (G K : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]

/-- The precise original pointwise tensor identity holds throughout the
whole source cap chart for the real linear stock rotation or reflection. -/
theorem classStockCuspMap_tensor (c : ParabolicCuspClass G) (d : ParabolicCuspClass K)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) : GroupFilledTensorPullback G K (classStockCuspMap G K c d L) := by
  intro x hx
  let p := newPoint G c
  let q := newPoint K d
  let e := classStockCuspMap G K c d L
  let A := centerFilledChart G c
  let B := centerFilledChart K d
  have hp : x ∈ A.source := (classStockCuspMap_source G K c d L) ▸ hx
  have hq : e x ∈ B.source := (classStockCuspMap_target G K c d L) ▸ (e.map_source hx)
  have hG : (B ∘ e ∘ A.symm : ℂ → ℂ) =ᶠ[𝓝 (A x)] (L : ℂ → ℂ) := by
    filter_upwards [A.open_target.mem_nhds (A.map_source hp)] with z hz
    change B (e (A.symm z)) = L z
    rw [classStockCuspMap_chart_apply G K c d L (A.symm z) (A.map_target hz)]
    exact congrArg L (A.right_inv hz)
  let M := L.toLinearIsometry.toContinuousLinearMap
  have hDL : HasFDerivAt (B ∘ e ∘ A.symm : ℂ → ℂ) M (A x) :=
    (M.hasFDerivAt (x := A x)).congr_of_eventuallyEq hG
  apply group_filled_chart_tangent_of_selected_charts G K e x p q hx hp hq hDL.differentiableAt
  intro v
  change Real.sqrt (centerWeight (B (e x))) * ‖fderiv ℝ (B ∘ e ∘ A.symm : ℂ → ℂ) (A x) v‖ =
    Real.sqrt (centerWeight (A x)) * ‖v‖
  rw [classStockCuspMap_chart_apply G K c d L x hp,hDL.fderiv,original_centerWeight_eq_of_norm_eq (L.norm_map (A x))]
  change Real.sqrt (centerWeight (A x)) * ‖L v‖ = _
  rw [L.norm_map]

/-- Both directions of the genuine stock map satisfy the exact tensor test. -/
theorem classStockCuspMap_tensor_symm (c : ParabolicCuspClass G) (d : ParabolicCuspClass K)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) : GroupFilledTensorPullback K G (classStockCuspMap G K c d L).symm := by
  intro y hy
  have h := classStockCuspMap_tensor K G d c L.symm y
    ((classStockCuspMap_source K G d c L.symm).symm ▸ (classStockCuspMap_target G K c d L ▸ hy))
  exact h

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance tensorFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance tensorFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance tensorSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance tensorSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The precise original pointwise tensor identity holds throughout the
whole source cap chart for the real linear stock rotation or reflection. -/
theorem actualStockCuspMap_tensor (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) : FilledTensorPullback C D (actualStockCuspMap C D j k L) := by
  simpa only [FilledTensorPullback,GroupFilledTensorPullback,
    actualStockCuspMap,filledLocalCoordinateMap,groupPointCoefficient_eq_pointCoefficient] using
    classStockCuspMap_tensor C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L

/-- Both directions of the genuine stock map satisfy the exact tensor test. -/
theorem actualStockCuspMap_tensor_symm (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) : FilledTensorPullback D C (actualStockCuspMap C D j k L).symm := by
  simpa only [FilledTensorPullback,GroupFilledTensorPullback,
    actualStockCuspMap,filledLocalCoordinateMap,groupPointCoefficient_eq_pointCoefficient] using
    classStockCuspMap_tensor_symm C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L


end WP.V5.Spectral.ActualFilledNormal
