import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Strong continuity suffices for the localized trace once the same
Hilbert–Schmidt localization bounds both sides of the resolvent. -/

noncomputable section
set_option autoImplicit false

open Set InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

variable {E I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [TopologicalSpace X]

/-- A Hilbert–Schmidt sandwich preserves continuity of the trace for a
uniformly bounded strongly continuous middle family. The summands are the
actual diagonal entries in the supplied Hilbert basis. -/
theorem hilbertSchmidt_sandwich_trace_continuousOn
    (basis : HilbertBasis I ℂ E) (S : E →L[ℂ] E) (A : X → E →L[ℂ] E)
    (U : Set X) (M : ℝ) (hS : Summable (fun i => ‖S (basis i)‖ ^ 2))
    (hBound : ∀ p ∈ U, ‖A p‖ ≤ M)
    (hA : ∀ v : E, ContinuousOn (fun p => A p v) U) :
    ContinuousOn (fun p => ∑' i, inner ℂ (basis i) (S.adjoint (A p (S (basis i))))) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let h (i : I) (p : U) := inner ℂ (S (basis i)) (A p.val (S (basis i)))
  have hCont (i : I) : Continuous (h i) :=
    continuous_const.inner (continuousOn_iff_continuous_domRestrict.mp (hA (S (basis i))))
  have hBound' (i : I) (p : U) : ‖h i p‖ ≤ M * ‖S (basis i)‖ ^ 2 := by
    calc
      _ ≤ ‖S (basis i)‖ * ‖A p.val (S (basis i))‖ := norm_inner_le_norm _ _
      _ ≤ ‖S (basis i)‖ * (‖A p.val‖ * ‖S (basis i)‖) :=
        mul_le_mul_of_nonneg_left ((A p.val).le_opNorm _) (norm_nonneg _)
      _ = ‖A p.val‖ * ‖S (basis i)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBound p.val p.property) (sq_nonneg _)
  have hSum := continuous_tsum hCont (hS.mul_left M) hBound'
  change Continuous (fun p : U => ∑' i, inner ℂ (basis i) (S.adjoint (A p.val (S (basis i)))))
  simpa only [ContinuousLinearMap.adjoint_inner_right,h] using hSum

end WP.V5.Spectral.SchulzeExact
