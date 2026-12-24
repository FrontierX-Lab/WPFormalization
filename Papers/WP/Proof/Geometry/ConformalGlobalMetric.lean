import Papers.WP.Proof.Geometry.ConformalLocalMetric

noncomputable section
open scoped ContDiff Topology Manifold ComplexConjugate

namespace WP.Geometry.ConformalChern
open ProjectiveNodal ProjectiveLineBundle FubiniStudy

def conformalSectionPairing (φ : PLine → ℝ) (s t : ∀ p, HyperplaneFiber p)
    (p : PLine) : ℂ := conformalPairing φ p (s p) (t p)

theorem conformalPairing_eq_chart (φ : PLine → ℝ) (i : Bool) (p : PLine)
    (hp : p ∈ (lineChart i).source) (u v : HyperplaneFiber p) :
    conformalPairing φ p u v = conformalFramePairing (scalarChart φ i) (lineChart i p)
      (hyperplaneFiberEquiv i p hp u) (hyperplaneFiberEquiv i p hp v) := by
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  simp only [conformalPairing, conformalFramePairing, scalarChart, Function.comp_apply, he,
    hyperplanePairing_eq_chart i p hp]

theorem conformalSectionPairing_differentiable (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ)
    (s t : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : HyperplaneTotal)) p) :
    MDifferentiableAt projectiveRealModel 𝓘(ℝ,ℂ) (conformalSectionPairing φ s t) p := by
  have hreal := hφ.mdifferentiableAt (by simp) (x := p)
  have he := (Real.differentiable_exp (φ p)).mdifferentiableAt.comp p hreal
  convert he.smul (sectionPairing_differentiable s t p hs ht) using 1
  funext q
  rfl

theorem conformalSectionPairing_chart (φ : PLine → ℝ) (i : Bool)
    (s t : ∀ p, HyperplaneFiber p) :
    conformalSectionPairing φ s t ∘ pointPatch i =
      (fun z => conformalFramePairing (scalarChart φ i) z
        (hyperplaneLocalCoefficient i s z) (hyperplaneLocalCoefficient i t z)) := by
  funext z
  change conformalPairing φ (pointPatch i z) (s (pointPatch i z)) (t (pointPatch i z)) = _
  rw [conformalPairing_eq_chart φ i _ (pointPatch_mem_lineChart i z), lineChart_pointPatch]
  simp only [hyperplaneLocalCoefficient, Function.comp_apply,
    hyperplaneSectionCoefficient_eq i _ _ (pointPatch_mem_lineChart i z)]

/-- Hermitian compatibility on arbitrary actually differentiable sections of
the unchanged O(1) total space, for the genuine conformal metric `exp(φ) h_FS`. -/
theorem conformalCovariantDerivative_metric (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ)
    (s t : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p)
    (ht : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,t q⟩ : HyperplaneTotal)) p)
    (v : TangentSpace projectiveRealModel p) :
    mvfderiv projectiveRealModel (conformalSectionPairing φ s t) p v =
      conformalPairing φ p (conformalCovariantDerivative φ hφ s p v) (t p) +
      conformalPairing φ p (s p) (conformalCovariantDerivative φ hφ t p v) := by
  let i := preferredChart p
  have hp := preferredChart_mem p
  rw [mvfderiv_eq_chart i _ p hp (conformalSectionPairing_differentiable φ hφ s t p hs ht),
    conformalSectionPairing_chart]
  simp only [ContinuousLinearMap.comp_apply]
  rw [conformalLocalDerivative_metric _ _ _ _ _
    ((scalarChart_smooth φ hφ i).differentiable (by simp) _)
    (hyperplaneLocalCoefficient_differentiable i s p hp hs)
    (hyperplaneLocalCoefficient_differentiable i t p hp ht),
    conformalPairing_eq_chart φ i p hp, conformalPairing_eq_chart φ i p hp,
    conformalCovariantDerivative_local φ hφ i s p hp hs v,
    conformalCovariantDerivative_local φ hφ i t p hp ht v]
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  simp only [conformalLocalDerivative, hyperplaneLocalCoefficient, Function.comp_apply, he,
    hyperplaneSectionCoefficient_eq i _ p hp]

end WP.Geometry.ConformalChern
