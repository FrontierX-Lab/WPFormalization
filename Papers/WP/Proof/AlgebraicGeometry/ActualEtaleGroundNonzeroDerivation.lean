import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleDifferentialMapDetection
import Mathlib.RingTheory.Kaehler.Polynomial

/-! A nonzero original differential on an actual étale chart is
detected on a genuine function from the original affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A T S : Type} [CommRing K] [CommRing A] [CommRing T] [CommRing S]
  [Algebra K A] [Algebra K T] [Algebra K S] [Algebra A T] [Algebra T S]
  [IsScalarTower K A T] [IsScalarTower K T S] [Algebra.Etale A T]

set_option maxHeartbeats 1300000 in
-- Detect the actual extended derivation by its value on the genuine original affine ground.
/-- If an actual derived affine-étale chart function has nonzero
differential on the new scheme, an actual function from the original
affine source has nonzero differential on that same scheme. -/
theorem exists_actualEtaleGround_nonzeroDerivative
    (t : T) (ht : D K S (algebraMap T S t) ≠ 0) :
    ∃ a : A, D K S (algebraMap T S (algebraMap A T a)) ≠ 0 := by
  let d := (D K S).compAlgebraMap T
  let F := d.liftKaehlerDifferential
  by_contra! h
  have hF : F = 0 := by
    apply actualEtaleDifferentialMap_eq_of_ground_D (A := A)
    intro x
    change d.liftKaehlerDifferential (D K T (algebraMap A T x)) = 0
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact h x
  apply ht
  have hT := DFunLike.congr_fun hF (D K T t)
  change d.liftKaehlerDifferential (D K T t) = 0 at hT
  rw [Derivation.liftKaehlerDifferential_comp_D] at hT
  exact hT

end WP.AlgebraicGeometry.MarkedCurves
