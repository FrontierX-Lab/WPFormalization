import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAnalyticDefect

/-! The actual four-contact determinant is analytic in the literal relative lower rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.Brownian.BC

private theorem real_analytic_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (h : ∀ i ∈ s, AnalyticAt ℝ (f i) x) : AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (analyticAt_const (v := (0 : ℝ)) (x := x))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 1750000 in
-- The original determinant uses every finite row coefficient with its unchanged sign and square.
/-- Analyticity of the true lower row evaluations gives analyticity of the exact polynomial
criterion for four coincident original contacts. -/
theorem actual_origin_four_contact_defect_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (M : E → Fin 4 → SL(2, ℝ))
    (hRow : ∀ (i : Fin 4) (j : Fin 2), AnalyticOnNhd ℝ (fun x => (M x i) 1 j) U) :
    AnalyticOnNhd ℝ (fun x => actualOriginFourContactDefect (M x)) U := by
  intro x hx
  have hMatrix (i j : Fin 4) :
      AnalyticAt ℝ (fun y => actualOriginFourContactMatrix (M y) i j) x := by
    fin_cases j
    · change AnalyticAt ℝ (fun y => ((M y i) 1 0)^2) x
      exact (hRow i 0 x hx).pow 2
    · change AnalyticAt ℝ (fun y => (M y i) 1 0 * (M y i) 1 1) x
      exact (hRow i 0 x hx).mul (hRow i 1 x hx)
    · change AnalyticAt ℝ (fun y => ((M y i) 1 1)^2) x
      exact (hRow i 1 x hx).pow 2
    · change AnalyticAt ℝ (fun _ : E => (1 : ℝ)) x
      exact analyticAt_const
  simp only [actualOriginFourContactDefect,Matrix.det_apply',Fin.prod_univ_four]
  apply real_analytic_finset_sum
  intro σ _
  exact analyticAt_const.mul (((hMatrix (σ 0) 0).mul (hMatrix (σ 1) 1)).mul
    (hMatrix (σ 2) 2) |>.mul (hMatrix (σ 3) 3))

/-- A demonstrated nonzero witness for the actual four-site determinant removes its zero locus
from the same positive FN coordinate measure as the marked source. -/
theorem actual_origin_four_contact_defect_fn_ae_ne_zero (g n : ℕ)
    (M : FNCoordinateSpace g n → Fin 4 → SL(2, ℝ))
    (hRow : ∀ (i : Fin 4) (j : Fin 2),
      AnalyticOnNhd ℝ (fun x => (M x i) 1 j) (fnPositiveCone g n))
    (hWitness : ∃ x ∈ fnPositiveCone g n, actualOriginFourContactDefect (M x) ≠ 0) :
    ∀ᵐ x ∂positiveCoordinateMeasure g n, actualOriginFourContactDefect (M x.val) ≠ 0 :=
  actual_positive_fn_analytic_defect_ae_ne_zero g n _
    (actual_origin_four_contact_defect_analyticOnNhd _ M hRow) hWitness

end WP.V5.Brownian.BC
