import Papers.WP.Proof.Geometry.HyperplaneConnectionTransition

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter Complex
open scoped Manifold ContDiff ComplexConjugate

lemma framePairing_contDiff :
    ContDiff ℝ ∞ (fun x : ℂ × (ℂ × ℂ) => framePairing x.1 x.2.1 x.2.2) := by
  exact ((Complex.conjCLE.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_snd.comp contDiff_snd)).mul
      (Complex.ofRealCLM.contDiff.comp (frameWeight_contDiff.comp contDiff_fst))

def hyperplaneSectionPairing (s t : ∀ p, HyperplaneFiber p) (p : PLine) : ℂ :=
  hyperplanePairing p (s p) (t p)

lemma sectionPairing_differentiable (s t : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : HyperplaneTotal)) p) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (hyperplaneSectionPairing s t) p := by
  let i := preferredChart p
  have hp := preferredChart_mem p
  have h1 := lineChart_real_differentiable i p hp
  have h2 := preferred_section_coefficient_differentiable s p hs
  have h3 := preferred_section_coefficient_differentiable t p ht
  have h23 : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ × ℂ)
      (fun q => (hyperplaneSectionCoefficient i s q,hyperplaneSectionCoefficient i t q)) p :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨h2,h3⟩
  have h123 : MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ × (ℂ × ℂ))
      (fun q => (lineChart i q,(hyperplaneSectionCoefficient i s q,hyperplaneSectionCoefficient i t q))) p :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨h1,h23⟩
  have h := (framePairing_contDiff.contMDiff.mdifferentiableAt (by simp)).comp p h123
  apply h.congr_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
  simp only [Function.comp_apply,hyperplaneSectionPairing,hyperplaneSectionCoefficient_eq i _ q hq]
  exact hyperplanePairing_eq_chart i q hq (s q) (t q)

lemma sectionPairing_chart (i : Bool) (s t : ∀ p, HyperplaneFiber p) :
    hyperplaneSectionPairing s t ∘ pointPatch i=
      (fun z => framePairing z (hyperplaneLocalCoefficient i s z) (hyperplaneLocalCoefficient i t z)) := by
  funext z
  change hyperplanePairing (pointPatch i z) (s (pointPatch i z)) (t (pointPatch i z))=_
  rw [hyperplanePairing_eq_chart i _ (pointPatch_mem_lineChart i z),lineChart_pointPatch]
  simp only [hyperplaneLocalCoefficient,Function.comp_apply,
    hyperplaneSectionCoefficient_eq i _ _ (pointPatch_mem_lineChart i z)]

/-- Full intrinsic Hermitian compatibility of the actual global Mathlib connection. -/
lemma hyperplaneCovariantDerivative_metric (s t : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : HyperplaneTotal)) p)
    (v : TangentSpace projectiveRealModel p) :
    mvfderiv projectiveRealModel (hyperplaneSectionPairing s t) p v=
      hyperplanePairing p (hyperplaneCovariantDerivative s p v) (t p)+
        hyperplanePairing p (s p) (hyperplaneCovariantDerivative t p v) := by
  let i := preferredChart p
  have hp := preferredChart_mem p
  rw [mvfderiv_eq_chart i _ p hp (sectionPairing_differentiable s t p hs ht),sectionPairing_chart]
  simp only [ContinuousLinearMap.comp_apply]
  rw [localCovariantDerivative_metric _ _ _ _
    (hyperplaneLocalCoefficient_differentiable i s p hp hs)
    (hyperplaneLocalCoefficient_differentiable i t p hp ht),
    hyperplanePairing_eq_chart i p hp,hyperplanePairing_eq_chart i p hp,
    hyperplaneCovariantDerivative_local i s p hp hs v,
    hyperplaneCovariantDerivative_local i t p hp ht v]
  have he : pointPatch i (lineChart i p)=p := (lineChart i).left_inv hp
  simp only [hyperplaneLocalCoefficient,Function.comp_apply,he,
    hyperplaneSectionCoefficient_eq i _ p hp]

end WP.Geometry.FubiniStudy
