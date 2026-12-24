import Papers.WP.Proof.Geometry.HyperplaneGlobalConnection
import Papers.WP.Proof.Geometry.ProjectiveChartTransition

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

def hyperplaneLocalCoefficient (i : Bool) (s : ∀ p, HyperplaneFiber p) : ℂ → ℂ :=
  hyperplaneSectionCoefficient i s ∘ pointPatch i

lemma hyperplaneLocalCoefficient_differentiable (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    DifferentiableAt ℝ (hyperplaneLocalCoefficient i s) (lineChart i p) :=
  chart_function_differentiable i _ p hp (section_coefficient_differentiable i s p hp hs)

lemma hyperplaneConnectionInChart_local (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (hyperplaneConnectionInChart i s p hp v)=
      localCovariantDerivative (hyperplaneLocalCoefficient i s) (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v) := by
  rw [hyperplaneConnectionInChart_coordinate,mvfderiv_eq_chart i _ p hp
    (section_coefficient_differentiable i s p hp hs)]
  simp only [localCovariantDerivative,hyperplaneLocalCoefficient,Function.comp_apply,
    ContinuousLinearMap.comp_apply]
  have he : pointPatch i (lineChart i p)=p := (lineChart i).left_inv hp
  rw [he]
  ring

lemma hyperplaneLocalCoefficient_change (i j : Bool) (hij : i≠j)
    (s : ∀ p, HyperplaneFiber p) (z : ℂ) (hz : z≠0) :
    hyperplaneLocalCoefficient j s z=inverseSection (hyperplaneLocalCoefficient i s) z := by
  change hyperplaneSectionCoefficient j s (pointPatch j z)=z*
    hyperplaneSectionCoefficient i s (pointPatch i z⁻¹)
  rw [sectionCoefficient_change j i s (pointPatch j z) (pointPatch_mem_lineChart j z)
    (pointPatch_other_mem i j hij z hz)]
  have ht : scalarTransition j i (pointPatch j z)=z := by
    simp only [scalarTransition,Ne.symm hij,ite_false,lineChart_pointPatch]
  rw [ht,pointPatch_change i j hij z hz]

lemma localCovariantDerivative_congr_germ {s t : ℂ → ℂ} {z : ℂ}
    (h : s=ᶠ[𝓝 z] t) (v : ℂ) :
    localCovariantDerivative s z v=localCovariantDerivative t z v := by
  rw [localCovariantDerivative,localCovariantDerivative,h.fderiv_eq,h.eq_of_nhds]

lemma hyperplane_coordinate_inverse (i j : Bool) (hij : i≠j) (p : PLine)
    (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source) (u : HyperplaneFiber p) :
    hyperplaneFiberEquiv j p hj u=hyperplaneFiberEquiv i p hi u/(lineChart i p) := by
  rw [hyperplane_coordinate_change i j p hi hj]
  have ht : scalarTransition j i p=(lineChart i p)⁻¹ := by
    simp only [scalarTransition,Ne.symm hij,ite_false]
    exact chart_coordinate_inverse i j hij p hi hj
  rw [ht]
  ring

/-- The selected-chart construction agrees with every valid actual chart. -/
lemma hyperplaneConnectionInChart_independent (i j : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hi : p∈(lineChart i).source) (hj : p∈(lineChart j).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    hyperplaneConnectionInChart i s p hi=hyperplaneConnectionInChart j s p hj := by
  by_cases hij : i=j
  · subst j
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply (hyperplaneFiberEquiv j p hj).injective
  rw [hyperplane_coordinate_inverse i j hij p hi hj,
    hyperplaneConnectionInChart_local i s p hi hs v,
    hyperplaneConnectionInChart_local j s p hj hs v,
    chart_coordinate_inverse i j hij p hi hj,chart_derivative_inverse i j hij p hi hj v]
  have hz := chart_coordinate_nonzero i j hij p hi hj
  have he : hyperplaneLocalCoefficient j s=ᶠ[𝓝 (lineChart i p)⁻¹]
      inverseSection (hyperplaneLocalCoefficient i s) := by
    filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero hz)] with z hz
    exact hyperplaneLocalCoefficient_change i j hij s z hz
  rw [localCovariantDerivative_congr_germ he,
    localCovariantDerivative_inverseSection _ _ _ hz (hyperplaneLocalCoefficient_differentiable i s p hi hs)]

lemma hyperplaneCovariantDerivative_eq_chart (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    hyperplaneCovariantDerivative s p=hyperplaneConnectionInChart i s p hp :=
  hyperplaneConnectionInChart_independent _ i s p (preferredChart_mem p) hp hs

lemma hyperplaneCovariantDerivative_local (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (hyperplaneCovariantDerivative s p v)=
      localCovariantDerivative (hyperplaneLocalCoefficient i s) (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v) := by
  rw [hyperplaneCovariantDerivative_eq_chart i s p hp hs]
  exact hyperplaneConnectionInChart_local i s p hp hs v

end WP.Geometry.FubiniStudy
