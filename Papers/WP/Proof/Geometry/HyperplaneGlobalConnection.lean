import Papers.WP.Proof.Geometry.HyperplaneConnectionCoordinates

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold Filter
open scoped Manifold ContDiff

/-- The concrete connection operator written in one valid actual chart. -/
def hyperplaneConnectionInChart (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source) :
    TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p :=
  (realHyperplaneFiberEquiv i p hp).symm.toContinuousLinearMap ∘L
    (mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i s) p+
      (connectionCoeff (lineChart i p)*hyperplaneSectionCoefficient i s p) •
        mvfderiv projectiveRealModel (lineChart i) p)

lemma hyperplaneConnectionInChart_coordinate (i : Bool) (s : ∀ p, HyperplaneFiber p)
    (p : PLine) (hp : p∈(lineChart i).source) (v : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (hyperplaneConnectionInChart i s p hp v)=
      mvfderiv projectiveRealModel (hyperplaneSectionCoefficient i s) p v+
        connectionCoeff (lineChart i p)*hyperplaneSectionCoefficient i s p*
          mvfderiv projectiveRealModel (lineChart i) p v := by
  exact (hyperplaneFiberEquiv i p hp).apply_symm_apply _

/-- An actual global operator on sections of the actual O(1), selecting the
existing preferred chart at each point. -/
def hyperplaneGlobalOperator (s : ∀ p, HyperplaneFiber p) (p : PLine) :
    TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p :=
  hyperplaneConnectionInChart (preferredChart p) s p (preferredChart_mem p)

lemma hyperplaneGlobalOperator_isCovariantDerivative :
    IsCovariantDerivativeOn (I:=projectiveRealModel) hyperplaneModel hyperplaneGlobalOperator Set.univ where
  add {s t p} hs ht _ := by
    have hs' := preferred_section_coefficient_differentiable s p hs
    have ht' := preferred_section_coefficient_differentiable t p ht
    apply ContinuousLinearMap.ext
    intro v
    apply (hyperplaneFiberEquiv (preferredChart p) p (preferredChart_mem p)).injective
    simp only [hyperplaneGlobalOperator,_root_.add_apply,map_add,
      hyperplaneConnectionInChart_coordinate]
    rw [hyperplaneSectionCoefficient_add_deriv _ s t p (preferredChart_mem p) hs' ht',
      hyperplaneSectionCoefficient_add _ s t p (preferredChart_mem p)]
    simp only [_root_.add_apply]
    ring
  leibniz {s g p} hs hg _ := by
    have hs' := preferred_section_coefficient_differentiable s p hs
    apply ContinuousLinearMap.ext
    intro v
    apply (realHyperplaneFiberEquiv (preferredChart p) p (preferredChart_mem p)).injective
    change hyperplaneFiberEquiv _ p _ (hyperplaneGlobalOperator (g • s) p v)=_
    simp only [hyperplaneGlobalOperator,_root_.add_apply,_root_.smul_apply,
      map_add,map_smul,ContinuousLinearMap.smulRight_apply,
      hyperplaneConnectionInChart_coordinate]
    rw [hyperplaneSectionCoefficient_smul_deriv _ s g p (preferredChart_mem p) hs' hg,
      hyperplaneSectionCoefficient_real_smul _ s g p (preferredChart_mem p)]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
    rw [hyperplaneSectionCoefficient_eq _ s p (preferredChart_mem p)]
    simp only [realHyperplaneFiberEquiv_apply,hyperplaneConnectionInChart_coordinate,Complex.real_smul]
    rw [hyperplaneSectionCoefficient_eq _ s p (preferredChart_mem p)]
    ring

/-- The Mathlib bundled covariant derivative, with its laws proved for actual
manifold-differentiable sections and real scalar functions. -/
def hyperplaneCovariantDerivative :
    CovariantDerivative projectiveRealModel hyperplaneModel HyperplaneFiber :=
  ⟨hyperplaneGlobalOperator,hyperplaneGlobalOperator_isCovariantDerivative⟩

end WP.Geometry.FubiniStudy
