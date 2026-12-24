import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientPullback
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenIntegration

/-! Pullback on the even graded summands respects products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)}
  (F : OpenSmoothChartMap C D)

private def shift {p q : ℕ} (h : p = q) :
    C.closedFormQuotient p ≃ₗ[ℝ] C.closedFormQuotient q := by
  subst q
  exact LinearEquiv.refl ℝ _

private theorem shift_pullback {p q : ℕ} (h : p = q) (a : D.closedFormQuotient p) :
    F.pullbackQuotient q (shift (C := D) h a) =
      shift (C := C) h (F.pullbackQuotient p a) := by
  subst q
  rfl

theorem product_pullback {p q : ℕ} (a : D.evenClass p) (b : D.evenClass q) :
    F.pullbackQuotient (2 * (p + q)) (GradedMonoid.GMul.mul (A := D.evenClass) a b) =
      GradedMonoid.GMul.mul (A := C.evenClass)
        (F.pullbackQuotient (2 * p) a) (F.pullbackQuotient (2 * q) b) := by
  change F.pullbackQuotient (2 * (p + q))
      (shift (C := D) (Nat.mul_add 2 p q).symm (D.quotientWedge (2 * p) (2 * q) a b)) =
    shift (C := C) (Nat.mul_add 2 p q).symm
      (C.quotientWedge (2 * p) (2 * q)
        (F.pullbackQuotient (2 * p) a) (F.pullbackQuotient (2 * q) b))
  rw [F.shift_pullback,F.pullbackQuotient_wedge]

def summandPullback (i : ℕ) : D.evenClass i →+ C.evenCohomologyRing :=
  (DirectSum.of C.evenClass i).comp (F.pullbackQuotient (2 * i)).toAddMonoidHom


end WP.Geometry.Cohomology.OpenSmoothChartMap
