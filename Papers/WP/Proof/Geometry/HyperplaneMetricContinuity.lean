import Papers.WP.Proof.Geometry.HyperplaneHermitian

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Complex Bundle Filter
open scoped ContDiff ComplexConjugate

def hyperplaneTotalNormSq (q : HyperplaneTotal) : ℝ := hyperplaneNormSq q.proj q.snd

lemma hyperplaneTotalNormSq_eq_chart (i : Bool) (q : HyperplaneTotal)
    (hq : q.proj∈(lineChart i).source) :
    hyperplaneTotalNormSq q=frameNormSq (lineChart i q.proj) (hyperplaneChartCoefficient i q) := by
  rw [hyperplaneTotalNormSq,hyperplaneNormSq_eq_chart i q.proj hq,
    hyperplaneChartCoefficient_eq i q hq]

lemma hyperplaneTotalNormSq_continuousOn (i : Bool) :
    ContinuousOn hyperplaneTotalNormSq {q : HyperplaneTotal | q.proj∈(lineChart i).source} := by
  have hp : Continuous (fun q : HyperplaneTotal => q.proj) :=
    FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ) HyperplaneFiber
  have hz : ContinuousOn (fun q : HyperplaneTotal => lineChart i q.proj)
      {q | q.proj∈(lineChart i).source} :=
    (lineChart i).continuousOn.comp hp.continuousOn (fun _ h => h)
  have hh := (hyperplaneChartCoefficient_continuousOn i).norm.pow 2
  have hw := frameWeight_contDiff.continuous.comp_continuousOn hz
  exact (hh.mul hw).congr (fun q hq => hyperplaneTotalNormSq_eq_chart i q hq)

/-- Continuity on the actual Hom-bundle total-space topology. -/
lemma hyperplaneTotalNormSq_continuous : Continuous hyperplaneTotalNormSq := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i,hi⟩ := exists_lineChart q.proj
  apply (hyperplaneTotalNormSq_continuousOn i q hi).continuousAt
  exact ((lineChart i).open_source.preimage
    (FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ) HyperplaneFiber)).mem_nhds hi

/-- The local metric in genuine bundle coordinates is smooth over R. -/
lemma hyperplane_chart_metric_contDiff :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => frameNormSq p.1 p.2) := by
  exact ((contDiff_norm_sq ℝ).comp contDiff_snd).mul
    (frameWeight_contDiff.comp contDiff_fst)

lemma hyperplaneNormSq_finite (z : ℂ) (f : HyperplaneFiber (z:PLine)) :
    hyperplaneNormSq (z:PLine) f=
      ‖f ⟨(z,1),Submodule.mem_span_singleton_self _⟩‖^2/(1+‖z‖^2) := by
  rw [hyperplaneNormSq_eq_chart false _ (finite_mem_chart z),hyperplane_finite_coordinate]
  change frameNormSq (lineChart false (pointPatch false z)) _ = _
  rw [lineChart_pointPatch]
  rfl

lemma hyperplaneNormSq_at_infinity (f : HyperplaneFiber (OnePoint.infty:PLine)) :
    hyperplaneNormSq (OnePoint.infty:PLine) f=‖f ⟨(1,0),Submodule.mem_span_singleton_self _⟩‖^2 := by
  have hi : (OnePoint.infty:PLine)∈(lineChart true).source := by
    rw [lineChart_source,pointPatch_range_inverse]
    simp
  have hz : lineChart true (OnePoint.infty:PLine)=0 := by
    rw [lineChart_eq_coordinates true _ hi]
    simp [lineCoordinates]
  rw [hyperplaneNormSq_eq_chart true _ hi,hyperplaneFiberEquiv_apply,frameNormSq,hz]
  have he : (fiberEquiv true (OnePoint.infty:PLine) hi).symm 1=
      (⟨(1,0),Submodule.mem_span_singleton_self _⟩ : TautologicalFiber (OnePoint.infty:PLine)) := by
    apply Subtype.ext
    rw [fiberEquiv_symm_apply,hz]
    simp [patchVector]
  rw [he]
  simp [frameWeight,denominator]

end WP.Geometry.FubiniStudy
