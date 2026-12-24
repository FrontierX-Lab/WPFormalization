import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionRingProduct
import Mathlib.Algebra.Ring.Fin

/-! Coordinates on the actual two singular points and their four branches use
the original point evaluations on the corresponding reduced conductor opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (U : X.Opens)

/-- The actual coordinates of the two original points are their rational residues. -/
def actualFiniteReducedOpenTwoPoints (e : Fin 2 ≃ U.toScheme) : Γ(X, U) ≃+* K × K :=
  (actualFiniteReducedOpenSectionRingProduct q U).trans
    ((RingEquiv.piCongrLeft' (fun _ : U.toScheme => K) e.symm).trans (RingEquiv.piFinTwo _))

theorem actualFiniteReducedOpenTwoPoints_apply (e : Fin 2 ≃ U.toScheme) (r : Γ(X, U)) :
    actualFiniteReducedOpenTwoPoints q U e r =
      (actualFiniteReducedOpenSectionRingProduct q U r (e 0),
        actualFiniteReducedOpenSectionRingProduct q U r (e 1)) := rfl

private def fourScalars : (Fin 2 × Fin 2 → K) ≃+* (K × K) × (K × K) where
  toFun r := ((r (0, 0), r (0, 1)), (r (1, 0), r (1, 1)))
  invFun r a :=
    (RingEquiv.piFinTwo (fun _ : Fin 2 => K)).symm
      ((RingEquiv.piFinTwo (fun _ : Fin 2 => K × K)).symm r a.1) a.2
  left_inv r := by
    funext a
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv r := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Each pair of original normalized branches is evaluated over its own singular point. -/
def actualFiniteReducedOpenFourBranches (e : Fin 2 × Fin 2 ≃ U.toScheme) :
    Γ(X, U) ≃+* (K × K) × (K × K) :=
  (actualFiniteReducedOpenSectionRingProduct q U).trans
    ((RingEquiv.piCongrLeft' (fun _ : U.toScheme => K) e.symm).trans fourScalars)

theorem actualFiniteReducedOpenFourBranches_apply (e : Fin 2 × Fin 2 ≃ U.toScheme)
    (r : Γ(X, U)) : actualFiniteReducedOpenFourBranches q U e r =
      ((actualFiniteReducedOpenSectionRingProduct q U r (e (0, 0)),
        actualFiniteReducedOpenSectionRingProduct q U r (e (0, 1))),
      (actualFiniteReducedOpenSectionRingProduct q U r (e (1, 0)),
        actualFiniteReducedOpenSectionRingProduct q U r (e (1, 1)))) := rfl

end WP.AlgebraicGeometry.MarkedCurves
