import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalDerivatives
import Mathlib.RingTheory.Etale.Kaehler

/-! The actual coordinate basis and its two derivations transport along any formally étale ambient map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
variable [Algebra R A] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [FormallyEtale A T]

/-- The actual ambient differential basis after an étale extension of its coefficient algebra. -/
def relativeNodeBaseChangedCoordinateBasis (b : Basis (Fin 2) A Ω[A⁄R]) :
    Basis (Fin 2) T Ω[T⁄R] :=
  (b.baseChange T).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T)

/-- The transported basis consists of differentials of the transported original functions. -/
theorem relativeNodeBaseChangedCoordinateBasis_apply (b : Basis (Fin 2) A Ω[A⁄R])
    (i : Fin 2) (x : A) (h : b i = KaehlerDifferential.D R A x) :
    relativeNodeBaseChangedCoordinateBasis (T := T) b i =
      KaehlerDifferential.D R T (algebraMap A T x) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T
  change e ((b.baseChange T) i) = _
  rw [Basis.baseChange_apply, h]
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A T x).symm

/-- The derivative in an actual transported coordinate commutes with the original étale extension. -/
theorem relativeNodeBaseChangedCoordinateDerivation_apply (b : Basis (Fin 2) A Ω[A⁄R])
    (i : Fin 2) (x : A) :
    relativeNodeCoordinateDerivation (relativeNodeBaseChangedCoordinateBasis (T := T) b) i (algebraMap A T x) =
      algebraMap A T (relativeNodeCoordinateDerivation b i x) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T
  change (((b.baseChange T).map e).repr (KaehlerDifferential.D R T (algebraMap A T x))) i = _
  rw [Basis.map_repr, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

end WP.AlgebraicGeometry
