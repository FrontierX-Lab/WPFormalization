import Papers.WP.Proof.Local.FixedTuple.Bounds

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.Stage1.OverlapTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple

/-- Exact source M_R^(2j) ordered-pair cap for a genuinely joint test on
ONE actual fixed subgroup, at TWO independent root frames. M precedes all
groups/orders/subsets/tests/frames, and the complete quotient may have
infinite area. This pointwise count does not assert a WP expectation. -/
theorem uniform_ordered_tuple_pair_sum_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (Gamma : SurfaceGroup) (j : ℕ)
      (S T : Set (PrimitiveDeckTuple Gamma j))
      (F : (Fin j → PSL2) → (Fin j → PSL2) → ℝ≥0∞) (C : ℝ≥0∞),
      (∀ a b, F a b ≤ C) → ∀ h k : PSL2,
      tupleSum Gamma R j S (fun a => tupleSum Gamma R j T (F a) k) h ≤
        (M : ℝ≥0∞)^(2*j)*C := by
  obtain ⟨M,hM⟩ := uniform_tupleSum_bound R hR
  refine ⟨M,?_⟩
  intro Gamma j S T F C hF h k
  calc
    _ ≤ (M : ℝ≥0∞)^j*((M : ℝ≥0∞)^j*C) :=
      hM Gamma j S _ _ (fun a => hM Gamma j T (F a) C (hF a) k) h
    _ = _ := by rw [←mul_assoc,←pow_add,two_mul]

end WP.V5.Stage1.OverlapTransport
