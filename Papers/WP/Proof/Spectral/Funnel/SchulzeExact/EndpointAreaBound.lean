import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointFiniteArea
import Papers.WP.Proof.Geometry.SemiIdealBoundary

/-! The two original zero-waist strips each have the exact area of the
closed ideal triangle, yielding the original endpoint area budget. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet

private theorem closedHeckeStrip_two_triangle :
    closedHeckeStrip 2 = closedSemiIdealTriangle 0 1 0 Real.pi := by
  ext z
  simp only [closedHeckeStrip,closedSemiIdealTriangle,mem_ofPred_eq,Real.cos_zero,Real.cos_pi,
    mul_one,mul_neg_one,zero_add,sub_zero,one_pow]
  norm_num [abs_le]
  tauto

theorem volume_closed_zero_waist_strip : volume (closedHeckeStrip 2) = ENNReal.ofReal Real.pi := by
  rw [closedHeckeStrip_two_triangle,
    volume_closedSemiIdealTriangle _ _ _ _ zero_lt_one le_rfl Real.pi_pos.le le_rfl,sub_zero]

/-- The actual endpoint surface has area at most that of two ideal
triangles. The degree-two strip enclosure uses the original endpoint
group and its original Dirichlet area. -/
theorem zero_waist_source_area_le_two_pi :
    let := literalNormalSourceFamily.discrete 0
    let := literalNormalSourceFamily.free 0
    OrbitSurface.area (sourceGroup 0) univ ≤ ENNReal.ofReal (2 * Real.pi) := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0
  let D := closedHeckeStrip 2
  let I := fun z : ℍ => heckeInversion • z
  have hCover : dirichletCell (sourceGroup 0) UpperHalfPlane.I ⊆ D ∪ I ⁻¹' D := by
    rw [zero_sourceGroup_eq]
    exact fun z hz => dirichletCell_closedHeckeStrip_or_inversion 2 (by norm_num) z hz
  have hD : MeasurableSet D := by
    rw [show D = closedSemiIdealTriangle 0 1 0 Real.pi from closedHeckeStrip_two_triangle]
    exact (isClosed_closedSemiIdealTriangle _ _ _ _).measurableSet
  have hI : MeasurePreserving I volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ heckeInversion) volume
  have hInv : volume (I ⁻¹' D) = volume D := hI.measure_preimage hD.nullMeasurableSet
  rw [area_univ_eq_volume_dirichletCell (sourceGroup 0) UpperHalfPlane.I]
  calc
    _ ≤ volume (D ∪ I ⁻¹' D) := measure_mono hCover
    _ ≤ volume D + volume (I ⁻¹' D) := measure_union_le _ _
    _ = _ := by
      rw [hInv,show volume D = ENNReal.ofReal Real.pi from volume_closed_zero_waist_strip,
        ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
      congr 1
      ring

end WP.V5.Spectral.SchulzeExact
