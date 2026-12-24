import Papers.WP.Proof.Geometry.FubiniStudyMetric
import Papers.WP.Proof.Geometry.HyperplaneCoordinates

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open OnePoint Set Topology Complex
open OnePointMobiusTopology
open scoped ContDiff ComplexConjugate

lemma inverse_chart_coordinate (z : ℂ) (hz : z≠0) :
    lineChart true (z:PLine)=z⁻¹ := by
  rw [lineChart_eq_coordinates true _ (finite_nonzero_mem_inverse_chart z hz)]
  simp [lineCoordinates,reciprocal_coe z hz,finiteValue_coe]

/-- Chart independence on the actual dual tautological fibers. -/
lemma hyperplane_framePairing_independent (i j : Bool) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source)
    (u v : HyperplaneFiber p) :
    framePairing (lineChart i p) (hyperplaneFiberEquiv i p hi u)
      (hyperplaneFiberEquiv i p hi v) =
    framePairing (lineChart j p) (hyperplaneFiberEquiv j p hj u)
      (hyperplaneFiberEquiv j p hj v) := by
  have hft : ∀ (p : PLine) (h0 : p∈(lineChart false).source)
      (h1 : p∈(lineChart true).source) (u v : HyperplaneFiber p),
      framePairing (lineChart false p) (hyperplaneFiberEquiv false p h0 u)
        (hyperplaneFiberEquiv false p h0 v) =
      framePairing (lineChart true p) (hyperplaneFiberEquiv true p h1 u)
        (hyperplaneFiberEquiv true p h1 v) := by
    intro p h0 h1 u v
    rw [lineChart_source,pointPatch_range_finite] at h0
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h0
    have hz : z≠0 := by
      rw [lineChart_source,pointPatch_range_inverse] at h1
      intro hz
      exact h1 (congrArg OnePoint.some hz)
    rw [hyperplane_finite_transition z hz u,hyperplane_finite_transition z hz v,
      inverse_chart_coordinate z hz]
    change framePairing (lineChart false (pointPatch false z)) _ _ = _
    rw [lineChart_pointPatch,framePairing_inverse_chart z _ _ hz]
  cases i <;> cases j
  · rfl
  · exact hft p hi hj u v
  · exact (hft p hj hi u v).symm
  · rfl

/-- The Hermitian pairing on the actual continuous dual fibers of the
represented lines in C². The preceding theorem makes the chosen chart immaterial. -/
def hyperplanePairing (p : PLine) (u v : HyperplaneFiber p) : ℂ :=
  let i := Classical.choose (exists_lineChart p)
  let hi := Classical.choose_spec (exists_lineChart p)
  framePairing (lineChart i p) (hyperplaneFiberEquiv i p hi u)
    (hyperplaneFiberEquiv i p hi v)

lemma hyperplanePairing_eq_chart (i : Bool) (p : PLine) (hp : p∈(lineChart i).source)
    (u v : HyperplaneFiber p) :
    hyperplanePairing p u v=framePairing (lineChart i p)
      (hyperplaneFiberEquiv i p hp u) (hyperplaneFiberEquiv i p hp v) :=
  hyperplane_framePairing_independent _ i p _ hp u v

lemma hyperplanePairing_conj_symm (p : PLine) (u v : HyperplaneFiber p) :
    conj (hyperplanePairing p u v)=hyperplanePairing p v u := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  rw [hyperplanePairing_eq_chart i p hi,hyperplanePairing_eq_chart i p hi,
    framePairing_conj_symm]

lemma hyperplanePairing_linear_right (p : PLine) (u v w : HyperplaneFiber p) (a b : ℂ) :
    hyperplanePairing p u (a • v+b • w)=
      a*hyperplanePairing p u v+b*hyperplanePairing p u w := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  simp only [hyperplanePairing_eq_chart i p hi,map_add,_root_.map_smul,smul_eq_mul]
  exact framePairing_linear_right _ _ _ _ _ _

lemma hyperplanePairing_self_nonneg (p : PLine) (v : HyperplaneFiber p) :
    0≤(hyperplanePairing p v v).re := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  rw [hyperplanePairing_eq_chart i p hi,framePairing_self,Complex.ofReal_re]
  exact frameNormSq_nonneg _ _

lemma hyperplanePairing_self_pos (p : PLine) (v : HyperplaneFiber p) (hv : v≠0) :
    0<(hyperplanePairing p v v).re := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  rw [hyperplanePairing_eq_chart i p hi,framePairing_self,Complex.ofReal_re]
  apply frameNormSq_pos
  intro h
  exact hv ((hyperplaneFiberEquiv i p hi).injective (h.trans (map_zero _).symm))

/-- Sum-of-squares metric in the actual ambient C², not the product maximum norm. -/
def tautologicalNormSq (p : PLine) (v : TautologicalFiber p) : ℝ :=
  ‖v.val.1‖^2+‖v.val.2‖^2

def hyperplaneNormSq (p : PLine) (v : HyperplaneFiber p) : ℝ :=
  (hyperplanePairing p v v).re

lemma hyperplaneNormSq_eq_chart (i : Bool) (p : PLine) (hp : p∈(lineChart i).source)
    (v : HyperplaneFiber p) :
    hyperplaneNormSq p v=frameNormSq (lineChart i p) (hyperplaneFiberEquiv i p hp v) := by
  rw [hyperplaneNormSq,hyperplanePairing_eq_chart i p hp,framePairing_self,Complex.ofReal_re]

lemma tautologicalNormSq_eq_chart (i : Bool) (p : PLine) (hp : p∈(lineChart i).source)
    (v : TautologicalFiber p) :
    tautologicalNormSq p v=‖fiberEquiv i p hp v‖^2*denominator (lineChart i p) := by
  have he := (fiberEquiv i p hp).symm_apply_apply v
  conv_lhs => rw [←he]
  simp only [tautologicalNormSq,fiberEquiv_symm_apply]
  cases i <;> simp only [patchVector,Bool.false_eq_true,ite_false,ite_true,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,norm_mul,denominator] <;> ring

/-- Exact dual-norm identity: on a line, every nonzero vector attains the
operator norm for the ambient Hermitian metric. -/
lemma hyperplaneNormSq_duality (p : PLine) (f : HyperplaneFiber p) (v : TautologicalFiber p) :
    ‖f v‖^2=hyperplaneNormSq p f*tautologicalNormSq p v := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  rw [hyperplaneNormSq_eq_chart i p hi,tautologicalNormSq_eq_chart i p hi]
  have he : f v=fiberEquiv i p hi v*hyperplaneFiberEquiv i p hi f := by
    conv_lhs => rw [←(hyperplaneFiberEquiv i p hi).symm_apply_apply f]
    rfl
  rw [he,norm_mul,frameNormSq,frameWeight]
  field_simp [(denominator_pos (lineChart i p)).ne']

end WP.Geometry.FubiniStudy
