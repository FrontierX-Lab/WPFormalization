import Papers.WP.Proof.Geometry.ProjectiveClutchingCoordinates
import Papers.WP.Proof.Geometry.HyperplaneCoordinates
import Papers.WP.Proof.Geometry.AnalyticScalarBundleAssembly

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal ProjectiveLineBundle WP.CircleLift Set Topology Bundle
open scoped Manifold ContDiff

def identityBoundary : C(Circle,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
theorem identityBoundary_ne_zero (z : Circle) : identityBoundary z≠0 := z.coe_ne_zero

abbrev IdentityClutchingFiber := ClutchingFiber identityBoundary identityBoundary_ne_zero
abbrev IdentityClutchingTotal := ClutchingTotal identityBoundary identityBoundary_ne_zero

theorem radialClutchingScalar_identity (b : PLine) (hb : b∈projectiveClutchingOverlap) :
    radialClutchingScalar identityBoundary b = lineChart false b := by
  rw [radialClutchingScalar,dite_eq_left (overlap_coordinate_ne_zero b hb)]
  change (‖lineChart false b‖:ℂ)*(lineChart false b/(‖lineChart false b‖:ℂ))=_
  have hn : (‖lineChart false b‖:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (overlap_coordinate_ne_zero b hb))
  field_simp

theorem inverse_chart_eq_inverse_finite (b : PLine) (hb : b∈projectiveClutchingOverlap) :
    lineChart true b=(lineChart false b)⁻¹ := by
  have hz : lineChart false b∈lineOverlap false true := by
    simpa [lineOverlap] using overlap_coordinate_ne_zero b hb
  have h := lineChart_transition_formula false true (lineChart false b) hz
  change lineChart true (pointPatch false (lineChart false b))=_ at h
  have he : pointPatch false (lineChart false b)=b := (lineChart false).left_inv hb.1
  rw [he] at h
  simpa [lineTransition] using h

theorem identity_coordScalar_eq (i j : Bool) (b : PLine)
    (hi : b∈(lineChart i).source) (hj : b∈(lineChart j).source) :
    coordScalar (radialClutchingScalar identityBoundary) i j b=scalarTransition j i b := by
  cases i <;> cases j
  · simp [coordScalar,scalarTransition]
  · simp only [coordScalar,scalarTransition,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true]
    rw [radialClutchingScalar_identity b ⟨hi,hj⟩,inverse_chart_eq_inverse_finite b ⟨hi,hj⟩]
  · simp only [coordScalar,scalarTransition,Bool.false_eq_true,Bool.true_eq_false,ite_false]
    exact radialClutchingScalar_identity b ⟨hj,hi⟩
  · simp [coordScalar,scalarTransition]

def hyperplaneModelCoordinate (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) :
    HyperplaneFiber b ≃L[ℂ] ClutchingModel :=
  (hyperplaneTrivialization i).continuousLinearEquivAt ℂ b (by simpa using hb)

theorem hyperplaneModelCoordinate_one (i : Bool) (b : PLine) (hb : b∈(lineChart i).source)
    (v : HyperplaneFiber b) : hyperplaneModelCoordinate i b hb v 1=hyperplaneFiberEquiv i b hb v :=
  hyperplaneChartCoefficient_eq i ⟨b,v⟩ hb

theorem hyperplaneModelCoordinate_change (i j : Bool) (b : PLine)
    (hi : b∈(lineChart i).source) (hj : b∈(lineChart j).source) (v : HyperplaneFiber b) :
    hyperplaneModelCoordinate j b hj v =
      coordScalar (radialClutchingScalar identityBoundary) i j b • hyperplaneModelCoordinate i b hi v := by
  apply ContinuousLinearMap.ext_ring
  change hyperplaneModelCoordinate j b hj v 1 =
    coordScalar (radialClutchingScalar identityBoundary) i j b * hyperplaneModelCoordinate i b hi v 1
  rw [hyperplaneModelCoordinate_one,hyperplaneModelCoordinate_one,identity_coordScalar_eq i j b hi hj]
  exact hyperplane_coordinate_change i j b hi hj v

theorem clutchingCoordinate_change (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i j : Bool) (b : PLine) (hi : b∈(lineChart i).source) (hj : b∈(lineChart j).source)
    (v : ClutchingFiber f hf b) :
    clutchingCoordinate f hf j b hj v =
      coordScalar (radialClutchingScalar f) i j b • clutchingCoordinate f hf i b hi v := by
  let w : ClutchingModel := v
  change coordScalar (radialClutchingScalar f) (clutchingIndex b) j b • w =
    coordScalar (radialClutchingScalar f) i j b •
      (coordScalar (radialClutchingScalar f) (clutchingIndex b) i b • w)
  rw [smul_smul]
  rw [coordScalar_comp (fun k => (lineChart k).source) (radialClutchingScalar f)
    (radialClutchingScalar_ne_zero f hf) (clutchingIndex b) i j b
    ⟨⟨Classical.choose_spec (exists_lineChart b),hi⟩,hj⟩]

end WP.Geometry.ComplexClutching
