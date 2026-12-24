import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralZeroGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedEndReadout

/-! At the original zero waist the same three marked words, regions,
and initial localized Green kernels agree with the positive indexing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
local instance : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0

/-- Each original primitive generator has the same marked index at
zero as in the positive-waist family. -/
theorem actual_green_end_generator_zero (j : Fin 3) :
    actualPositiveGreenEndGenerator 0 j = (originalEndpointCuspPrimitive j).val := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [actualPositiveGreenEndGenerator,originalEndpointCuspPrimitive,Fin.lastCases_last,
      Fin.lastCases_last]
    rfl
  · rw [actualPositiveGreenEndGenerator,originalEndpointCuspPrimitive,Fin.lastCases_castSucc,
      Fin.lastCases_castSucc]

/-- The common end regions agree with the exact three original cusp
cutouts when the marked region is the pinched cusp. -/
theorem actual_green_end_region_zero (j : Fin 3) :
    actualPositiveGreenEndRegion 0 (actualZeroGreenEndRegion (Fin.last 2)) j =
      actualZeroGreenEndRegion j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [actualPositiveGreenEndRegion,Fin.lastCases_last]
  · rw [actualPositiveGreenEndRegion,Fin.lastCases_castSucc,actualZeroGreenEndRegion,
      originalEndpointCuspPrimitive,Fin.lastCases_castSucc]

/-- The ordinary and pinched cusp regions at zero are open, saturated
and inject into the original quotient modulo their precise periods. -/
theorem actual_zero_green_end_geometry (j : Fin 3) :
    let Γ := sourceGroup 0
    let γ := actualPositiveGreenEndGenerator 0 j
    let V := actualPositiveGreenEndRegion 0 (actualZeroGreenEndRegion (Fin.last 2)) j
    IsOpen V ∧ (∀ g : Subgroup.zpowers γ, ∀ x, g • x ∈ V ↔ x ∈ V) ∧
      ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        ∃ g : Subgroup.zpowers γ, g • x = y := by
  dsimp only
  rw [actual_green_end_generator_zero,actual_green_end_region_zero]
  let γ := originalEndpointCuspPrimitive j
  refine ⟨isOpen_displacementRegion γ.val _,?_,?_⟩
  · intro g x
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change ((g : sourceGroup 0) : SL(2, ℝ)) • x ∈ displacementRegion γ.val (1/4) ↔ _
    rw [← hn,Subgroup.coe_zpow]
    exact zpow_mem_displacementRegion γ.val (1/4) n x
  · exact original_parabolic_displacement_cutout_fibres γ.val γ.property (1/4) le_rfl

/-- The exact same localized initial marked kernel computes the zero
trace in the common period indexing. -/
theorem actual_green_initial_marked_diagonal_zero
    (χ : Fin 3 → OrbitSurface (sourceGroup 0) → ℝ) (r w : ℝ) :
    actualPositiveGreenMarkedDiagonal 0 (actualZeroGreenEndRegion (Fin.last 2)) χ r w =
      actualZeroGreenMarkedDiagonal χ r w := by
  funext j x
  rw [actualPositiveGreenMarkedDiagonal,actualZeroGreenMarkedDiagonal,
    actual_green_end_region_zero,actual_green_end_generator_zero]
  rfl

end WP.V5.Spectral.SchulzeExact
