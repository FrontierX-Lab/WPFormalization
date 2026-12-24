import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyWedge
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasMultiplicativePullback

/-! The actual pullback is multiplicative on the closed-form quotients used
for the even cohomology ring. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenSmoothChartMap

section Quotient

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}
  (P : OpenSmoothChartMap C D)

/-- Pullback sends each actual closed form to a closed form of the same degree. -/
def pullbackClosed (n : ℕ) : D.closedForms n →ₗ[ℝ] C.closedForms n :=
  ((P.pullbackFormLinear n).comp (D.closedForms n).subtype).codRestrict (C.closedForms n) (by
    intro z
    change C.differential n (P.pullbackForm z.val) = 0
    rw [P.differential_pullbackForm, z.property]
    exact (P.pullbackFormLinear (n + 1)).map_zero)

private theorem pullbackClosed_mem_exact {n : ℕ} (z : D.closedForms n) (hz : z ∈ D.exactForms n) :
    P.pullbackClosed n z ∈ C.exactForms n := by
  cases n with
  | zero =>
    rw [D.exactForms_zero] at hz
    rw [(Submodule.mem_bot ℝ).mp hz, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [D.exactForms_succ] at hz
    obtain ⟨α, rfl⟩ := hz
    rw [C.exactForms_succ]
    exact ⟨P.pullbackForm α, Subtype.ext (P.differential_pullbackForm α)⟩

/-- Pullback on the actual quotient of closed forms preserves cohomological degree. -/
def pullbackQuotient (n : ℕ) :
    (D.closedForms n ⧸ D.exactForms n) →ₗ[ℝ] (C.closedForms n ⧸ C.exactForms n) :=
  (D.exactForms n).mapQ (C.exactForms n) (P.pullbackClosed n) fun z hz =>
    P.pullbackClosed_mem_exact z hz

theorem pullbackQuotient_mk {n : ℕ} (z : D.closedForms n) :
    P.pullbackQuotient n ((D.exactForms n).mkQ z) =
      (C.exactForms n).mkQ (P.pullbackClosed n z) := rfl

end Quotient

section Product

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)} (P : OpenSmoothChartMap C D)

/-- The induced map on the actual quotient preserves wedge multiplication. -/
theorem pullbackQuotient_wedge {p q : ℕ} (a : D.closedFormQuotient p)
    (b : D.closedFormQuotient q) :
    P.pullbackQuotient (p + q) (D.quotientWedge p q a b) =
      C.quotientWedge p q (P.pullbackQuotient p a) (P.pullbackQuotient q b) := by
  refine Submodule.Quotient.induction_on (D.exactForms p) a ?_
  intro α
  refine Submodule.Quotient.induction_on (D.exactForms q) b ?_
  intro β
  simp only [← Submodule.mkQ_apply, D.quotientWedge_mk, C.quotientWedge_mk, P.pullbackQuotient_mk]
  apply congrArg (C.exactForms (p + q)).mkQ
  apply Subtype.ext
  exact P.pullbackForm_wedge α.val β.val

/-- The induced map on the actual quotient preserves the degree-zero unit. -/
theorem pullbackQuotient_wedgeUnit :
    P.pullbackQuotient 0 D.quotientWedgeUnit = C.quotientWedgeUnit := by
  change P.pullbackQuotient 0 ((D.exactForms 0).mkQ D.closedWedgeUnit) =
    (C.exactForms 0).mkQ C.closedWedgeUnit
  rw [P.pullbackQuotient_mk]
  apply congrArg (C.exactForms 0).mkQ
  apply Subtype.ext
  exact P.pullbackForm_wedgeUnit

end Product

end WP.Geometry.Cohomology.OpenSmoothChartMap
