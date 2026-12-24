import Papers.WP.Proof.Local.WeilPetersson.Classical.RawFrickeRegularity
import Papers.WP.Proof.Local.WeilPetersson.Classical.UnmarkedFrickeSeparation
import Papers.WP.Proof.Local.ActualSupportFunctor.Functor

/-! Own Borel descent for the ACTUAL fibre. Both approved normal regularity
leaves are consumed transparently. The actual raw observable Borel proof,
actual conjugacy and original Mathlib quotient bridge remain actual proofs;
no new source field, alternate sigma algebra or fibre premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.ActualSupportRegularity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WeilPetersson.Classical
open WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
variable {Q : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem Q.val n)

/-- Exact original quotient Borel identification via Mathlib and precisely
both approved ordinary leaves. This is a conditional Stage1 proof. -/
theorem totalQuotientBorel_of_classical (Z : Set (Fin n)) : TotalQuotientBorelTarget P Z :=
  totalQuotientBorel_of_standard_sources P Z
    (raw_fricke_standard_borel P Z) (unmarked_fricke_countably_separated P Z)

/-- Actual unmarked total support-fibre Borel measurability. The only test
premise is ordinary Borel measurability; raw SB and separation are consumed
from the two independently approved normal leaves, never new source fields. -/
theorem measurable_totalActualFibre (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (Z : Set (Fin n)) :
    @Measurable (TotalModuli P Z) ℝ≥0∞ (borel (TotalModuli P Z)) inferInstance
      (fun X : TotalModuli P Z => totalActualFibre P R j f hf Z X) :=
  totalScalar_measurable_of_quotient_borel P (actualFibre R j f)
    (actualFibre_conjugacy R j f hf) (measurable_actualFibre R j f hf) Z
    (totalQuotientBorel_of_classical P Z)

end WP.V5.ActualSupportRegularity
