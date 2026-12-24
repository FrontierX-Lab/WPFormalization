import Papers.WP.Proof.Geometry.ProjectiveChartDerivative

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open OnePointMobiusTopology
open scoped Manifold ContDiff

lemma chart_coordinate_mem_overlap (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    lineChart i p∈lineOverlap i j := by
  rw [←lineChart_transition_source]
  refine ⟨(lineChart i).map_source hi,?_⟩
  change (lineChart i).symm (lineChart i p)∈(lineChart j).source
  rwa [(lineChart i).left_inv hi]


lemma chart_coordinate_change (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    lineChart j p=lineTransition i j (lineChart i p) := by
  have h := lineChart_transition_formula i j (lineChart i p) (chart_coordinate_mem_overlap i j p hi hj)
  change lineChart j ((lineChart i).symm (lineChart i p))=_ at h
  rwa [(lineChart i).left_inv hi] at h

lemma chart_coordinate_nonzero (i j : Bool) (hij : i≠j) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) : lineChart i p≠0 := by
  simpa [lineOverlap,hij] using chart_coordinate_mem_overlap i j p hi hj

lemma chart_coordinate_inverse (i j : Bool) (hij : i≠j) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    lineChart j p=(lineChart i p)⁻¹ := by
  rw [chart_coordinate_change i j p hi hj]
  simp [lineTransition,hij]

lemma lineChart_pointPatch_other (i j : Bool) (hij : i≠j) (z : ℂ) (hz : z≠0) :
    lineChart j (pointPatch i z)=z⁻¹ := by
  have h := lineChart_transition_formula i j z (by simpa [lineOverlap,hij] using hz)
  simpa only [OpenPartialHomeomorph.trans_apply,lineChart_symm_apply,lineTransition,
    hij,ite_false] using h

lemma pointPatch_change (i j : Bool) (hij : i≠j) (z : ℂ) (hz : z≠0) :
    pointPatch j z=pointPatch i z⁻¹ := by
  cases i <;> cases j <;> simp_all [pointPatch,reciprocal_coe]

lemma pointPatch_other_mem (i j : Bool) (hij : i≠j) (z : ℂ) (hz : z≠0) :
    pointPatch j z∈(lineChart i).source := by
  rw [pointPatch_change i j hij z hz]
  exact pointPatch_mem_lineChart i z⁻¹

lemma fderiv_complex_inverse (z : ℂ) (hz : z≠0) :
    fderiv ℝ (fun w : ℂ => w⁻¹) z=
      (-(z^2)⁻¹) • ContinuousLinearMap.id ℝ ℂ := by
  rw [(hasFDerivAt_inv' (𝕜:=ℝ) hz).fderiv]
  ext v
  simp only [_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    _root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring

lemma chart_derivative_inverse (i j : Bool) (hij : i≠j) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source)
    (v : TangentSpace projectiveRealModel p) :
    mvfderiv projectiveRealModel (lineChart j) p v=
      -(mvfderiv projectiveRealModel (lineChart i) p v)/(lineChart i p)^2 := by
  rw [mvfderiv_eq_chart i (lineChart j) p hi (lineChart_real_differentiable j p hj)]
  have hz := chart_coordinate_nonzero i j hij p hi hj
  have he : ((lineChart j) ∘ pointPatch i)=ᶠ[𝓝 (lineChart i p)] (fun z : ℂ => z⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z hz
    exact lineChart_pointPatch_other i j hij z hz
  rw [he.fderiv_eq,fderiv_complex_inverse _ hz]
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring

end WP.Geometry.FubiniStudy
