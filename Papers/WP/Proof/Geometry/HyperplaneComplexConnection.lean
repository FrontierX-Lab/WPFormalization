import Papers.WP.Proof.Geometry.HyperplaneConnectionTransition

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

lemma sectionCoefficient_complex_smul (i : Bool) (a : ℂ) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source) :
    hyperplaneSectionCoefficient i (a • s) p=a*hyperplaneSectionCoefficient i s p := by
  simp only [hyperplaneSectionCoefficient_eq i _ p hp,Pi.smul_apply,map_smul,smul_eq_mul]

lemma mvfderiv_const_complex_mul (a : ℂ) (f : PLine → ℂ) (p : PLine)
    (hf : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) f p) :
    mvfderiv projectiveRealModel (fun q => a*f q) p=a • mvfderiv projectiveRealModel f p := by
  let L : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  change mvfderiv projectiveRealModel (L ∘ f) p=_
  rw [mvfderiv_complex_comp hf L.differentiableAt,L.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The real covariant derivative preserves the original complex line structure,
so it is a complex connection on the same O(1), not merely a real rank-two operator. -/
lemma hyperplaneCovariantDerivative_complex_smul (a : ℂ) (s : ∀ p, HyperplaneFiber p)
    (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    hyperplaneCovariantDerivative (a • s) p=a • hyperplaneCovariantDerivative s p := by
  let i := preferredChart p
  have hp := preferredChart_mem p
  have hc := preferred_section_coefficient_differentiable s p hs
  have he : hyperplaneSectionCoefficient i (a • s)=ᶠ[𝓝 p]
      (fun q => a*hyperplaneSectionCoefficient i s q) := by
    filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
    exact sectionCoefficient_complex_smul i a s q hq
  have hd := (mvfderiv_eq_of_eventuallyEq he).trans (mvfderiv_const_complex_mul a _ p hc)
  apply ContinuousLinearMap.ext
  intro v
  apply (hyperplaneFiberEquiv i p hp).injective
  change hyperplaneFiberEquiv i p hp (hyperplaneConnectionInChart i (a • s) p hp v)=
    hyperplaneFiberEquiv i p hp (a • hyperplaneConnectionInChart i s p hp v)
  rw [map_smul,smul_eq_mul,hyperplaneConnectionInChart_coordinate,
    hyperplaneConnectionInChart_coordinate,hd,sectionCoefficient_complex_smul i a s p hp]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

end WP.Geometry.FubiniStudy
