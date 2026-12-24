import Papers.WP.Proof.Geometry.HyperplaneConnectionMetric
import Papers.WP.Proof.Geometry.HyperplaneGlobalCurvature
import Papers.WP.Proof.Geometry.ConnectionCurvatureCommutator

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter Complex
open scoped Manifold ContDiff

/-- The global curvature acts by scalar multiplication on the actual line
fibers. Its value in every chart is the commutator of the concrete local
connection operators, applied to an arbitrary actual section coefficient. -/
lemma hyperplaneGlobalCurvature_commutator (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source)
    (hs : ContDiff ℝ 2 (hyperplaneLocalCoefficient i s))
    (v w : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (hyperplaneGlobalCurvature p ![v,w] • s p)=
      localCovariantDerivative
        (fun q => localCovariantDerivative (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p w)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p v)-
      localCovariantDerivative
        (fun q => localCovariantDerivative (hyperplaneLocalCoefficient i s) q
          (mvfderiv projectiveRealModel (lineChart i) p v)) (lineChart i p)
          (mvfderiv projectiveRealModel (lineChart i) p w) := by
  rw [localCovariantDerivative_commutator _ hs]
  rw [map_smul,smul_eq_mul,hyperplaneGlobalCurvature_eq_chart i p hp]
  have he : pointPatch i (lineChart i p)=p := (lineChart i).left_inv hp
  simp only [hyperplaneLocalCoefficient,Function.comp_apply,he,
    hyperplaneSectionCoefficient_eq i s p hp,curvatureInChart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

/-- The intrinsic global form has the proved positive normalization in every
real chart; the actual patch derivative is part of the pullback definition. -/
lemma globalCurvature_patch_normalized (i : Bool) (z : ℂ) :
    Complex.I/(2*Real.pi)*curvaturePatchPullback i z ![1,Complex.I]=(fsDensity z:ℂ) := by
  rw [curvaturePatchPullback_eq]
  exact normalized_curvature_density z

lemma globalCurvature_patch_integral (i : Bool) :
    (∫ z : ℂ, (Complex.I/(2*Real.pi)*curvaturePatchPullback i z ![1,Complex.I]).re)=1 := by
  simp_rw [globalCurvature_patch_normalized,Complex.ofReal_re]
  exact integral_fsDensity

end WP.Geometry.FubiniStudy
