import Papers.WP.Proof.Geometry.ActualLineConnectionCurvature

/-! The genuine connection-form transition of every actual complex-compatible
connection on the original O(1). The actual frame transition remains c=z. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open Bundle Set

theorem actual_frame_transition (z : ℂ) (hz : z ≠ 0) :
    globalFrame true (z : PLine) = z • globalFrame false (z : PLine) := by
  have h0 : (z : PLine) ∈ (lineChart false).source := pointPatch_mem_lineChart false z
  have h1 : (z : PLine) ∈ (lineChart true).source :=
    pointPatch_other_mem true false (by decide) z hz
  have h := hyperplane_coordinate_inverse false true (by decide) (z : PLine) h0 h1
    (globalFrame true (z : PLine))
  have hc : lineChart false (z : PLine) = z := lineChart_pointPatch false z
  rw [globalFrame_coordinate true _ h1,hc] at h
  apply (hyperplaneFiberEquiv false (z : PLine) h0).injective
  rw [(hyperplaneFiberEquiv false (z : PLine) h0).map_smul,globalFrame_coordinate false _ h0,
    smul_eq_mul,mul_one]
  exact (div_eq_one_iff_eq hz).mp h.symm

theorem actual_coordinate_transition (z : ℂ) (hz : z ≠ 0) (u : HyperplaneFiber (z : PLine)) :
    hyperplaneFiberEquiv true (z : PLine) (pointPatch_other_mem true false (by decide) z hz) u =
      hyperplaneFiberEquiv false (z : PLine) (pointPatch_mem_lineChart false z) u / z := by
  have hc : lineChart false (z : PLine) = z := lineChart_pointPatch false z
  simpa only [hc] using
    hyperplane_coordinate_inverse false true (by decide) (z : PLine)
      (pointPatch_mem_lineChart false z) (pointPatch_other_mem true false (by decide) z hz) u

theorem fubiniStudy_connection_inverse_difference (z v : ℂ) (hz : z ≠ 0) :
    connectionCoeff z⁻¹ * (-v / z^2) - connectionCoeff z * v = v / z := by
  rw [connectionCoeff_inverse z hz,connectionCoeff]
  field_simp [hz,denominator_complex_ne_zero z]
  ring

/-- The homogeneous part is the previously constructed actual global difference
one-form, pulled back by the true reciprocal map. -/
theorem differenceChartLinear_inverse (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E) (z v : ℂ) (hz : z ≠ 0) :
    differenceChartLinear D E true z⁻¹ (-v / z^2) = differenceChartLinear D E false z v := by
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
    (differenceChartLinear_compatible D E hD hE false true z (by simpa [lineOverlap] using hz))
  have ht : lineTransition false true = fun w : ℂ => w⁻¹ := by
    funext w
    simp [lineTransition]
  rw [ht,fderiv_complex_inverse z hz] at h
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul] at h
  have hv : -(z^2)⁻¹ * v = -v / z^2 := by ring
  rw [hv] at h
  exact h.symm

/-- The actual gauge law. Pointwise validity needs only the original connection
and complex scalar law; smoothness is needed later for the individual integrals. -/
theorem connectionChartLinear_inverse_gauge (D : Connection) (hD : ComplexCompatible D)
    (z v : ℂ) (hz : z ≠ 0) :
    connectionChartLinear D true z⁻¹ (-v / z^2) - connectionChartLinear D false z v = v / z := by
  have h := differenceChartLinear_inverse D hyperplaneCovariantDerivative hD
    fubiniStudy_complexCompatible z v hz
  simp only [differenceChartLinear,_root_.sub_apply,connectionChartLinear_fubiniStudy] at h
  have hfs := fubiniStudy_connection_inverse_difference z v hz
  linear_combination h + hfs

theorem connectionChartForm_inverse_gauge (D : Connection) (hD : ComplexCompatible D)
    (z v : ℂ) (hz : z ≠ 0) :
    connectionChartForm D true z⁻¹ ![-v / z^2] - connectionChartForm D false z ![v] = v / z :=
  connectionChartLinear_inverse_gauge D hD z v hz

end WP.Geometry.LineConnection
