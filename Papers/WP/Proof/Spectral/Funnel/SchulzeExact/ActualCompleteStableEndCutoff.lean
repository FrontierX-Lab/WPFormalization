import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedWallSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingInwardSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedEndpointProfileTransport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOrdinaryCuspProfileTransport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift

/-! The original lifted end cutoffs are the exact radial multipliers on
complete stable cyclic models, including the off-region zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open Axial.CyclicCoordinates ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- In the positive complete cyclic quotient, the actual lifted marked
cutoff is the same signed radial multiplier on the entire stable plane. -/
theorem actual_positive_marked_green_cutoff_complete_stable_area
    (s : ℝ) (hs : 0 < s) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s) hA) = i.val)
    (hParabolic : parabolicA (2 * Real.cosh (s / 4)) ∈ Γ)
    (k : ℝ) (hk : |k| = s)
    (hOrientation : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔
      0 < k * (coordinates (literalPinchingMarkedWord s) hA x).1)
    (V : Set ℍ) (χQ : OrbitSurface Γ → ℝ) (f : ℝ → ℝ)
    (hOn : ∀ x ∈ V, χQ (OrbitSurface.projection Γ x) =
      f (k * (coordinates (literalPinchingMarkedWord s) hA x).1))
    (hOff : ∀ x ∉ V, f (k * (coordinates (literalPinchingMarkedWord s) hA x).1) = 0)
    (a t : ℝ) :
    actualGreenEndCutoffLift V χQ (literalPositivePinchingPoint s hs a t) = f (-a) := by
  let x := literalPositivePinchingPoint s hs a t
  have hSide := original_positive_marked_wall_side_of_parabolic s hs hA hLen Γ C hconv hInv
    o ho i hAxis hParabolic (literal_positive_pinching_point_outside_axis_iff s hs) a t
  have hCoord := original_positive_marked_stable_area_signed s hs hA hLen k hk a t
    ((hOrientation x).symm.trans hSide)
  change actualGreenEndCutoffLift V χQ x = _
  by_cases hx : x ∈ V
  · rw [actualGreenEndCutoffLift,indicator_of_mem hx]
    change χQ (OrbitSurface.projection Γ x) = _
    rw [hOn x hx,hCoord]
  · rw [actualGreenEndCutoffLift,indicator_of_notMem hx,← hCoord,hOff x hx]

/-- The actual newly formed cusp uses the same complete positive-area
model multiplier f(-a), with the genuine off-region zero on that cusp. -/
theorem actual_marked_endpoint_green_cutoff_complete_stable_area
    (ε : ℝ) (hε : 0 < ε) (χQ : OrbitSurface (sourceGroup 0) → ℝ) (f : ℝ → ℝ)
    (a t : ℝ) (ha : 0 < a) :
    let Γ := sourceGroup 0
    let γ := originalPinchedCuspPrimitive
    let V := displacementRegion γ.val ε
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) γ
    (∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val ε,
      χQ (OrbitSurface.projection Γ x) = f (-1 / ((classUnitFrame Γ c)⁻¹ • x).im)) →
    (∀ b > (0 : ℝ), b⁻¹ ≤ uniformHeight ε → f (-b) = 0) →
    actualGreenEndCutoffLift V χQ (literalPinchingWorldPoint 0 a t le_rfl ha) = f (-a) := by
  intro Γ γ V c hOn hOff
  let P := literalPinchingEndpointFrame
  let x := literalPinchingWorldPoint 0 a t le_rfl ha
  let y : ℍ := ⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩
  have hx : x = P • y := literal_pinching_world_point_zero a t ha
  have hHeight : x ∈ V ↔ uniformHeight ε < a⁻¹ := by
    change x ∈ displacementRegion γ.val ε ↔ _
    rw [mem_displacementRegion_iff_actual_height P γ.val (-1) ε hε
      (Or.inr original_marked_endpoint_frame_period) x,hx,inv_smul_smul]
    simp only [actualHorocycleHeight,uniformHeight,abs_neg,abs_one]
    rfl
  by_cases h : x ∈ V
  · have hRead := original_marked_endpoint_cutoff_stable_area ε hε χQ
      (fun y => f (-1 / y)) a t ha (hHeight.mp h) hOn
    rw [actualGreenEndCutoffLift,indicator_of_mem h]
    change χQ (OrbitSurface.projection Γ x) = _
    simpa only [neg_div,one_div,inv_inv] using hRead
  · rw [actualGreenEndCutoffLift,indicator_of_notMem h,hOff a ha (le_of_not_gt (h ∘ hHeight.mpr))]

/-- The two unchanged primitive cusps have exactly the original height
cutoff on each whole stable width-one model. -/
theorem actual_ordinary_green_cutoff_complete_stable_height
    (s : ℝ≥0) (i : Fin 2) (ε : ℝ) (hε : 0 < ε)
    (χQ : OrbitSurface (sourceGroup s) → ℝ) (f : ℝ → ℝ) (y : ℍ) :
    let Γ := sourceGroup s
    let γ := originalOrdinaryCuspPrimitive s i
    let V := displacementRegion γ.val ε
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) γ
    let P := originalOrdinaryCuspFrame s i
    (∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val ε,
      χQ (OrbitSurface.projection Γ x) = f (((classUnitFrame Γ c)⁻¹ • x).im)) →
    (∀ b ≤ uniformHeight ε, f b = 0) →
    actualGreenEndCutoffLift V χQ (P • y) = f y.im := by
  intro Γ γ V c P hOn hOff
  have hHeight : P • y ∈ V ↔ uniformHeight ε < y.im := by
    change P • y ∈ displacementRegion γ.val ε ↔ _
    rw [mem_displacementRegion_iff_actual_height P γ.val 1 ε hε
      (Or.inl (original_ordinary_cusp_frame_period_one s i)) _,inv_smul_smul]
    simp only [actualHorocycleHeight,uniformHeight,abs_one]
  by_cases h : P • y ∈ V
  · rw [actualGreenEndCutoffLift,indicator_of_mem h]
    exact original_ordinary_cusp_cutoff_explicit_frame s i ε hε χQ f hOn y (hHeight.mp h)
  · rw [actualGreenEndCutoffLift,indicator_of_notMem h,hOff _ (le_of_not_gt (h ∘ hHeight.mpr))]

end WP.V5.Spectral.SchulzeExact
