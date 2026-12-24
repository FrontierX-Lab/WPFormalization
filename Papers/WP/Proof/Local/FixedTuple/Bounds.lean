import Papers.WP.Proof.Local.FixedTuple.Haar

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

/-- Genuine pointwise counting bound on the ACTUAL tuple observable. It is
not an assumed expectation bound and does not infer a finite-area funnel. -/
theorem tupleSum_le_card_pow (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (f : (Fin j → PSL2) → ℝ≥0∞)
    (C : ℝ≥0∞) (hf : ∀ a, f a ≤ C) (h : PSL2) :
    tupleSum Gamma R j S f h ≤ ((framedConfiguration Gamma R h).atoms.card : ℝ≥0∞)^j*C := by
  rw [tupleSum_eq_finite]
  have hn : Fintype.card (OrderedTuple (framedConfiguration Gamma R h).atoms j) ≤
      (framedConfiguration Gamma R h).atoms.card^j := by
    rw [orderedTuple_card]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ ∑ _t : OrderedTuple (framedConfiguration Gamma R h).atoms j, C := by
      apply Finset.sum_le_sum
      intro t _ht
      split_ifs
      · exact hf _
      · exact zero_le
    _ = (Fintype.card (OrderedTuple (framedConfiguration Gamma R h).atoms j) : ℝ≥0∞)*C := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast hn) C

/-- The proved uniform primitive-window cap supplies the count factor in
ALL actual fixed-subgroup fibers, even at infinite coarea and j=0. The
separate root-confinement/area estimate is not folded into this theorem. -/
theorem uniform_tupleSum_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (j : ℕ)
      (S : Set (PrimitiveDeckTuple Gamma j)) (f : (Fin j → PSL2) → ℝ≥0∞)
      (C : ℝ≥0∞), (∀ a, f a ≤ C) → ∀ h : PSL2,
      tupleSum Gamma R j S f h ≤ (M : ℝ≥0∞)^j*C := by
  obtain ⟨M,hM⟩ := frameConfiguration_uniform_cap R hR
  refine ⟨M,fun Gamma j S f C hf h => ?_⟩
  have hc := hM Gamma (frameProjection Gamma h)
  change (framedConfiguration Gamma R h).atoms.card ≤ M at hc
  apply (tupleSum_le_card_pow Gamma R j S f C hf h).trans
  exact mul_le_mul_left (pow_le_pow_left' (by exact_mod_cast hc) j) C

end WP.V5.Local.FixedTuple
