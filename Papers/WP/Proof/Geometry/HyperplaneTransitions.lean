import Papers.WP.Proof.Geometry.HyperplaneBundle

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal OnePoint Set Topology
open OnePointMobiusTopology

theorem frame_change (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    (fiberEquiv j p hj).symm 1=scalarTransition j i p • (fiberEquiv i p hi).symm 1 := by
  apply (fiberEquiv i p hi).injective
  rw [_root_.map_smul,(fiberEquiv i p hi).apply_symm_apply,smul_eq_mul,mul_one]
  cases i <;> cases j <;>
    simp [fiberEquiv,fiberLinearEquiv,fiberCoordinate,patchVector,scalarTransition]

/-- The dual coordinates transform by the inverse tautological transition. -/
theorem hyperplane_coordinate_change (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source)
    (v : HyperplaneFiber p) :
    hyperplaneFiberEquiv j p hj v=scalarTransition j i p*hyperplaneFiberEquiv i p hi v := by
  simp only [hyperplaneFiberEquiv_apply]
  rw [frame_change i j p hi hj, _root_.map_smul,smul_eq_mul]

theorem finite_mem_chart (z : ℂ) : (z:PLine)∈(lineChart false).source := by
  rw [lineChart_source]
  exact ⟨z,rfl⟩

theorem finite_nonzero_mem_inverse_chart (z : ℂ) (hz : z≠0) :
    (z:PLine)∈(lineChart true).source := by
  rw [lineChart_source,pointPatch_range_inverse]
  exact fun h => hz (OnePoint.coe_injective h)

/-- The standard O(1) transition c_infinity = c_zero / z, on the genuine dual
fibers over the same actual finite projective point. -/
theorem hyperplane_finite_transition (z : ℂ) (hz : z≠0)
    (v : HyperplaneFiber (z:PLine)) :
    hyperplaneFiberEquiv true (z:PLine) (finite_nonzero_mem_inverse_chart z hz) v =
      hyperplaneFiberEquiv false (z:PLine) (finite_mem_chart z) v/z := by
  rw [hyperplane_coordinate_change false true _ (finite_mem_chart z)
    (finite_nonzero_mem_inverse_chart z hz)]
  rw [scalarTransition,lineChart_eq_coordinates true _ (finite_nonzero_mem_inverse_chart z hz)]
  simp [lineCoordinates,reciprocal_coe z hz,finiteValue_coe,div_eq_mul_inv,mul_comm]

/-- The ordinary finite-chart frame evaluates the dual functional on (z,1). -/
theorem hyperplane_finite_coordinate (z : ℂ) (v : HyperplaneFiber (z:PLine)) :
    hyperplaneFiberEquiv false (z:PLine) (finite_mem_chart z) v =
      v ⟨(z,1),Submodule.mem_span_singleton_self _⟩ := by
  rw [hyperplaneFiberEquiv_apply]
  congr 1
  apply Subtype.ext
  rw [fiberEquiv_symm_apply]
  simp only [one_smul,patchVector,Bool.false_eq_true,ite_false]
  change (lineChart false (pointPatch false z),1)=(z,1)
  rw [lineChart_pointPatch]

end WP.Geometry.ProjectiveLineBundle
