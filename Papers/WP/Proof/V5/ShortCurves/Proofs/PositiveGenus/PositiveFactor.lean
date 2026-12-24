import Papers.WP.Proof.V5.ShortCurves.Proofs.PositiveGenus.Normalization

/-! A concrete analytic positive remainder for the literal separating series.
The finite sum retains the two ordered endpoint genera, including genus one. -/

noncomputable section
namespace WP.V5.Stage1.ShortPositiveGenus
open Set
open scoped BigOperators

/-- The sum of the actual positive cut-product remainders at zero physical
boundary lengths, with no desired factorization added to its definition. -/
def separatingPositiveR (P : PsiTheory) (g : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (g-1),
    TightSeparating.cutProductR P (RandomGeometry.primitiveSeparatingGenera g i)
      (fun _ => 1) (fun _ _ => 0) z

lemma separatingPositiveR_analyticAt (P : PsiTheory) (g : ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (separatingPositiveR P g) z := by
  apply Finset.analyticAt_fun_sum
  intro i _hi
  exact TightSeparating.cutProductR_analyticAt P _ _ _ z hz

lemma separatingPositiveR_positiveJets (P : PsiTheory) (g : ℕ) :
    PositiveConvolution.PositiveJets (separatingPositiveR P g) := by
  apply PositiveConvolution.PositiveJets.sum
  · intro i _hi
    exact TightSeparating.cutProductR_analyticAt P _ _ _ 0
      (by simpa only [norm_zero] using Analysis.xCritical_pos_parameter)
  · intro i _hi
    exact TightSeparating.cutProductR_positiveJets P _ _ _

lemma primitive_series_positive_factor (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    RandomGeometry.primitiveSeparatingSeries P g z =
      universalV P z ^ (2*g-2) * separatingPositiveR P g z := by
  unfold RandomGeometry.primitiveSeparatingSeries separatingPositiveR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hb := RandomGeometry.primitive_separating_genera_budget g i hg hi'
  rw [RandomGeometry.primitive_separating_term_eq_cut P g i hg hi' z hz,
    TightSeparating.cutProductG_factor P _ _ (by intro j; omega) hb.1 _
      (complexity g 0) hb.2.1 z hz]
  rfl

end WP.V5.Stage1.ShortPositiveGenus
