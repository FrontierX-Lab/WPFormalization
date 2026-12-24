import Papers.WP.Proof.Geometry.ConformalGlobalMetric
import Papers.WP.Proof.Geometry.ScalarLineCurvature
import Papers.WP.Proof.Analysis.Cohomology.GlobalTwoCohomology

noncomputable section
open scoped ContDiff Topology Manifold
open ContinuousAlternatingMap

namespace WP.Geometry.ConformalChern
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy SmoothForms

def conformalCoefficient (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  connectionCoeff z + partialDifferential φ z 1

theorem conformalCoefficient_smooth (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (conformalCoefficient φ) :=
  connectionCoeff_contDiff.add ((partialDifferential_contDiff φ hφ).clm_apply contDiff_const)

theorem partialDifferential_eq_coefficient (φ : ℂ → ℝ) (z v : ℂ) :
    partialDifferential φ z v = partialDifferential φ z 1 * v := by
  have h := complexPart_complex_mul (Complex.ofRealCLM.comp (fderiv ℝ φ z)) v 1
  simpa only [partialDifferential, mul_one, mul_comm] using h

theorem conformalLocalDerivative_scalar (φ : ℂ → ℝ) (s : ℂ → ℂ) :
    conformalLocalDerivative φ s = scalarLineDerivative (conformalCoefficient φ) s := by
  funext z v
  rw [conformalLocalDerivative, partialDifferential_eq_coefficient]
  simp only [scalarLineDerivative, localCovariantDerivative, conformalCoefficient]
  ring

theorem scalarLineForm_conformal (φ : PLine → ℝ) (i : Bool) :
    scalarLineForm (conformalCoefficient (scalarChart φ i)) =
      connectionForm + partialChartForm φ i := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  change conformalCoefficient (scalarChart φ i) z * v 0 =
    connectionCoeff z * v 0 + partialDifferential (scalarChart φ i) z (v 0)
  rw [partialDifferential_eq_coefficient, conformalCoefficient]
  ring

/-- The curvature representative is identified below both with the exterior
derivative of the actual local connection and with its differential commutator. -/
def conformalCurvature (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) : atlasForms 2 :=
  curvatureAtlas + atlasDifferential 1 (projectivePartial φ hφ)

theorem conformalCurvature_actual_pullback (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) (z : ℂ) :
    globalTensorPatchPullback (conformalCurvature φ hφ) i z =
      extDeriv (scalarLineForm (conformalCoefficient (scalarChart φ i))) z := by
  rw [globalTensorPatchPullback_eq, scalarLineForm_conformal]
  change extDeriv connectionForm z + extDeriv (partialChartForm φ i) z = _
  exact (extDeriv_add (connectionForm_contDiff.differentiable (by simp) z)
    ((partialChartForm_smooth φ hφ i).differentiable (by simp) z)).symm

theorem conformalCurvature_actual_commutator (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool)
    (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    conformalLocalDerivative (scalarChart φ i)
        (fun q => conformalLocalDerivative (scalarChart φ i) s q w) z v -
      conformalLocalDerivative (scalarChart φ i)
        (fun q => conformalLocalDerivative (scalarChart φ i) s q v) z w =
      globalTensorPatchPullback (conformalCurvature φ hφ) i z ![v,w] * s z := by
  simp_rw [conformalLocalDerivative_scalar]
  rw [conformalCurvature_actual_pullback]
  exact scalarLineDerivative_commutator _ s
    (conformalCoefficient_smooth _ (scalarChart_smooth φ hφ i)) hs z v w

theorem conformalCurvature_difference (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    conformalCurvature φ hφ - curvatureAtlas = atlasDifferential 1 (projectivePartial φ hφ) := by
  simp [conformalCurvature]

theorem conformalCurvature_same_class (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    twoClass (conformalCurvature φ hφ) = curvatureClass := by
  apply (twoClass_eq_iff _ _).2
  exact ⟨projectivePartial φ hφ, (conformalCurvature_difference φ hφ).symm⟩

/-- The intrinsic curvature acts on the unchanged actual O(1) fiber and is
the commutator of the already identified local connection operators. -/
theorem conformalGlobalCurvature_commutator (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool)
    (s : ∀ p, HyperplaneFiber p) (p : PLine) (hp : p ∈ (lineChart i).source)
    (hs : ContDiff ℝ 2 (hyperplaneLocalCoefficient i s))
    (v w : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (globalTensor (conformalCurvature φ hφ) p ![v,w] • s p) =
      conformalLocalDerivative (scalarChart φ i)
        (fun q => conformalLocalDerivative (scalarChart φ i) (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p w)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p v) -
      conformalLocalDerivative (scalarChart φ i)
        (fun q => conformalLocalDerivative (scalarChart φ i) (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p v)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p w) := by
  rw [conformalCurvature_actual_commutator φ hφ i _ hs,
    globalTensorPatchPullback_eq, map_smul, smul_eq_mul, globalTensor_eq_chart _ i p hp]
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  simp only [hyperplaneLocalCoefficient, Function.comp_apply, he,
    hyperplaneSectionCoefficient_eq i s p hp, tensorInChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

end WP.Geometry.ConformalChern
