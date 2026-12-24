import Papers.WP.Proof.Geometry.HyperplaneConnectionCoordinates

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

lemma lineChart_real_differentiable (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (lineChart i) p :=
  (contMDiffAt_of_mem_maximalAtlas (lineChart_real_mem_maximalAtlas i) hp).mdifferentiableAt
    (by simp)

lemma scalarTransition_real_differentiable (i j : Bool) (p : PLine)
    (hp : p∈(lineChart i).source) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (scalarTransition i j) p := by
  have he : scalarTransition i j=(fun p : PLine => if i=j then 1 else lineChart i p) := rfl
  rw [he]
  by_cases h : i=j
  · simp only [h,ite_true]
    exact mdifferentiableAt_const
  · simp only [h,ite_false]
    exact lineChart_real_differentiable i p hp

lemma sectionCoefficient_change (i j : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) :
    hyperplaneSectionCoefficient i s p=
      scalarTransition i j p*hyperplaneSectionCoefficient j s p := by
  simp only [hyperplaneSectionCoefficient_eq i s p hi,hyperplaneSectionCoefficient_eq j s p hj]
  exact hyperplane_coordinate_change j i p hj hi (s p)

/-- Every actual chart has differentiable coordinates for a differentiable
section; no additional smoothness hypothesis is placed on its coefficients. -/
lemma section_coefficient_differentiable (i : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (hyperplaneSectionCoefficient i s) p := by
  have hc := preferred_section_coefficient_differentiable s p hs
  have ht := scalarTransition_real_differentiable i (preferredChart p) p hp
  apply (ht.mul hc).congr_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp,
    (lineChart (preferredChart p)).open_source.mem_nhds (preferredChart_mem p)] with q hqi hqj
  exact sectionCoefficient_change i (preferredChart p) s q hqi hqj

end WP.Geometry.FubiniStudy
