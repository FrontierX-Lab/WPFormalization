import Papers.WP.Proof.External.Classical.ActualTopIntegralFromOrbifoldDensities

/-! Use a primitive of the difference of closed representatives and local
volume densities. There is no assumption about the total WP volume. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

open MeasureTheory Set
open scoped DirectSum
variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (RealChartPoint d))

set_option synthInstance.maxHeartbeats 160000 in
-- The instance search compares closed forms with their degree-wise quotients.
set_option maxHeartbeats 1400000 in
-- The graded inclusion and quotient map both use the degree-one module.
theorem shifted_representative {n : ℕ} (w Ω : C.closedForms 2)
    (ψ : Fin n → C.closedForms 2) (u : Fin n → ℝ) (η : C.forms 1)
    (h : C.differential 1 η = Ω.val - (w + ∑ i, u i • ψ i).val) :
    C.evenCohomologyClass 1 Ω =
      C.evenCohomologyClass 1 w + ∑ i, u i • C.evenCohomologyClass 1 (ψ i) := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (C.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * i)))
  have he : (C.exactForms 2).mkQ Ω = (C.exactForms 2).mkQ (w + ∑ i, u i • ψ i) := by
    rw [← sub_eq_zero, ← map_sub]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ, C.exactForms_succ]
    exact ⟨η, Subtype.ext h⟩
  let f := (DirectSum.lof ℝ ℕ C.evenClass 1).comp (C.exactForms 2).mkQ
  have e : f Ω = f (w + ∑ i, u i • ψ i) := congrArg (DirectSum.lof ℝ ℕ C.evenClass 1) he
  rw [map_add, map_sum] at e
  simp only [map_smul] at e
  exact e

end WP.Geometry.Cohomology.OpenSmoothChartArrows
