import Papers.WP.Proof.Geometry.FourPointMovingProjection

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Set Topology Filter
open scoped Manifold ContDiff Topology

def markedMovingChartScalar (i : Fin 3) (a : Fin 4) (z : ℂ × ℂ) : ℂ :=
  lineCoordinates (if a = 0 then true else false)
    (boundaryPointHomeomorph i
      (firstProjective (parametrization (markChartIndex (boundaryRelabel i a)) z)))

theorem markedMovingScalar_chart_inverse (i : Fin 3) (a : Fin 4) (z : ℂ × ℂ)
    (hz : z ∈ (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).target) :
    markedMovingScalar a ((fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).symm z) =
      markedMovingChartScalar i a z := by
  unfold markedMovingScalar markedMovingChartScalar
  rw [fourPointMovingPoint_chart_inverse _ _ _ hz]

/-- The moving-point differential on the actual vertical frame is computed in the actual
total-space chart. No bare model derivative is identified across unrelated tangent fibers. -/
theorem markedMovingScalar_vertical_frame_derivative (a : Fin 4) (i : Fin 3) (b : SmoothBase)
    (hi : (b.val : PLine) ∈ range (basePatch i)) :
    mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingScalar a) (fourPointSection a (b.val : PLine))
      ((markedVerticalCoordinateAt a i (b.val : PLine) hi).symm 1).val =
    fderiv ℂ (markedMovingChartScalar i a)
      (markChartCoordinates (boundaryRelabel i a) (baseScalarChart i (b.val : PLine)))
      (markedModelFrame (boundaryRelabel i a) (baseScalarChart i (b.val : PLine)) 1) := by
  let e := fixedGlobalChart i (markChartIndex (boundaryRelabel i a))
  let p := fourPointSection a (b.val : PLine)
  let v := markedModelFrame (boundaryRelabel i a) (baseScalarChart i (b.val : PLine)) 1
  have hp : p ∈ e.source := marked_global_chart_source_of_base a i (b.val : PLine) hi
  have heq : (markedMovingScalar a ∘ e.symm) =ᶠ[𝓝 (e p)] markedMovingChartScalar i a := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with z hz
    exact markedMovingScalar_chart_inverse i a z hz
  have hd : mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingScalar a ∘ e.symm) (e p) =
      mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingChartScalar i a) (e p) :=
    heq.mfderiv_eq
  have ho := (markedMovingScalar_analyticAt_smooth_section a b).mdifferentiableAt (by simp)
  have hs := (fixedGlobalChart_mdiff i (markChartIndex (boundaryRelabel i a))).symm.mdifferentiableAt
    (e.map_source hp)
  have ho' : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingScalar a) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact ho
  have hc := mfderiv_comp (e p) ho' hs
  rw [e.left_inv hp] at hc
  have hcv := congrArg (fun f : (ℂ × ℂ) →L[ℂ] ℂ => f v) hc
  rw [hd, mfderiv_eq_fderiv] at hcv
  rw [markedVerticalCoordinateAt_symm_val]
  calc
    _ = fderiv ℂ (markedMovingChartScalar i a) (e p) v := hcv.symm
    _ = _ := by rw [show e p = markChartCoordinates (boundaryRelabel i a)
      (baseScalarChart i (b.val : PLine)) from marked_global_chart_coordinates_of_base a i _ hi]

end WP.Geometry.ProjectiveNodal
