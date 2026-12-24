import Papers.WP.Proof.Geometry.Node.NodeSmoothingAlgebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Flatness of the actual XY parameter algebra. The module structure is
explicitly induced by the parameter homomorphism, not the coefficient inclusion.
-/
noncomputable section
namespace WP.Geometry.NodeSmoothing
open Polynomial
open scoped Polynomial.Bivariate

variable (K : Type*) [Field K]

theorem parameterModule_torsionFree :
    letI : Module K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra.toModule
    Module.IsTorsionFree K[X] K[X][Y] := by
  let : Algebra K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra
  let : Module K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra.toModule
  apply (Module.isTorsionFree_iff_algebraMap_injective (R := K[X]) (A := K[X][Y])).mpr
  exact parameterMap_injective K

/-- K[X,Y] is flat over K[T] for T acting by the actual polynomial XY. -/
theorem parameterModule_flat :
    letI : Module K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra.toModule
    Module.Flat K[X] K[X][Y] := by
  let : Algebra K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra
  let : Module K[X] K[X][Y] := (parameterMap K).toRingHom.toAlgebra.toModule
  have : Module.IsTorsionFree K[X] K[X][Y] := parameterModule_torsionFree K
  apply Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
  exact Submodule.isTorsionFree_iff_torsion_eq_bot.mp this

theorem parameterMap_flat : (parameterMap K).toRingHom.Flat := by
  exact parameterModule_flat K

end WP.Geometry.NodeSmoothing
