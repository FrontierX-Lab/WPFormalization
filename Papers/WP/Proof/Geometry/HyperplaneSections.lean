import Papers.WP.Proof.Geometry.HyperplaneCoordinates

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal Bundle Set Topology IsManifold Filter
open scoped Manifold ContDiff

/-- Restrict a genuine ambient complex linear form to each represented line. -/
def ambientFormSection (A : (ℂ × ℂ) →L[ℂ] ℂ) (p : PLine) : HyperplaneFiber p :=
  A.comp (tautologicalLine p).subtypeL

def ambientFormSectionTotal (A : (ℂ × ℂ) →L[ℂ] ℂ) (p : PLine) : HyperplaneTotal :=
  ⟨p,ambientFormSection A p⟩

theorem ambientFormSection_coordinate (A : (ℂ × ℂ) →L[ℂ] ℂ) (i : Bool)
    (p : PLine) (hp : p∈(lineChart i).source) :
    hyperplaneFiberEquiv i p hp (ambientFormSection A p)=A (patchVector i (lineChart i p)) := by
  rw [hyperplaneFiberEquiv_apply]
  change A (((fiberEquiv i p hp).symm 1).val)=_
  rw [fiberEquiv_symm_apply,one_smul]

theorem ambientFormSection_trivialization (A : (ℂ × ℂ) →L[ℂ] ℂ) (i : Bool)
    (p : PLine) (hp : p∈(lineChart i).source) :
    ((hyperplaneTrivialization i) (ambientFormSectionTotal A p)).2 =
      ContinuousLinearMap.toSpanSingleton ℂ (A (patchVector i (lineChart i p))) := by
  apply (ContinuousLinearMap.toSpanSingletonCLE.symm : (ℂ →L[ℂ] ℂ) ≃L[ℂ] ℂ).injective
  change ((hyperplaneTrivialization i) (ambientFormSectionTotal A p)).2 1=
    (ContinuousLinearMap.toSpanSingleton ℂ (A (patchVector i (lineChart i p)))) 1
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  exact (hyperplaneChartCoefficient_eq i (ambientFormSectionTotal A p) hp).trans
    (ambientFormSection_coordinate A i p hp)

theorem patchVector_analytic (i : Bool) : ContDiff ℂ ω (patchVector i) := by
  cases i
  · exact contDiff_id.prodMk contDiff_const
  · exact contDiff_const.prodMk contDiff_id

/-- Every ambient linear form restricts to a global holomorphic section of the
actual O(1) bundle, including the point at infinity. -/
theorem ambientFormSection_analytic (A : (ℂ × ℂ) →L[ℂ] ℂ) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (ambientFormSectionTotal A) := by
  intro p
  obtain ⟨i,hp⟩ := exists_lineChart p
  apply ((hyperplaneTrivialization i).contMDiffAt_iff (by
    change p∈(hyperplaneTrivialization i).baseSet
    simpa only [hyperplaneTrivialization_baseSet] using hp)).mpr
  refine ⟨contMDiffAt_id,?_⟩
  have hc := contMDiffAt_of_mem_maximalAtlas (lineChart_mem_maximalAtlas i) hp
  have hv := (patchVector_analytic i).comp_contMDiffAt hc
  have hA := A.contMDiffAt.comp p hv
  have he := (ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap :
    ℂ →L[ℂ] (ℂ →L[ℂ] ℂ)).contMDiffAt.comp p hA
  apply he.congr_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  exact ambientFormSection_trivialization A i q hq

end WP.Geometry.ProjectiveLineBundle
