import Papers.WP.Proof.Geometry.Node.NodeCoordinateKernel

/-! The genuine polynomial parameter map K[T] → K[X,Y], T ↦ XY.
Specializing the first coordinate X to 1 gives an explicit left inverse.
The parameter map is different from the usual coefficient inclusion K[X] → K[X][Y].
-/
noncomputable section
namespace WP.Geometry.NodeSmoothing
open Polynomial NodeAlgebra
open scoped Polynomial.Bivariate

variable (K : Type*) [CommRing K]

def parameterMap : K[X] →ₐ[K] K[X][Y] := Polynomial.aeval (innerX K * outerY K)

@[simp] theorem parameterMap_X : parameterMap K X = innerX K * outerY K := Polynomial.aeval_X _

/-- Scalar T acts by multiplication by XY for this precise module structure. -/
theorem parameterModule_X_smul (f : K[X][Y]) :
    @SMul.smul K[X] K[X][Y] (parameterMap K).toRingHom.toAlgebra.toSMul X f =
      (innerX K * outerY K) * f := by
  change parameterMap K X * f = (innerX K * outerY K) * f
  rw [parameterMap_X]

/-- Actual coefficient substitution X ↦ 1, retaining the outer variable Y. -/
def specializeFirstAtOne : K[X][Y] →ₐ[K] K[X] :=
  Polynomial.mapAlgHom (Polynomial.aeval (1 : K))

@[simp] theorem specializeFirstAtOne_innerX : specializeFirstAtOne K (innerX K) = 1 := by
  simp [specializeFirstAtOne, innerX]

@[simp] theorem specializeFirstAtOne_outerY : specializeFirstAtOne K (outerY K) = X := by
  simp [specializeFirstAtOne, outerY]

theorem specializeFirstAtOne_comp_parameterMap :
    (specializeFirstAtOne K).comp (parameterMap K) = AlgHom.id K K[X] := by
  apply Polynomial.algHom_ext
  simp

theorem parameterMap_leftInverse :
    Function.LeftInverse (specializeFirstAtOne K) (parameterMap K) := by
  intro p
  exact AlgHom.congr_fun (specializeFirstAtOne_comp_parameterMap K) p

theorem parameterMap_injective : Function.Injective (parameterMap K) :=
  (parameterMap_leftInverse K).injective

end WP.Geometry.NodeSmoothing
