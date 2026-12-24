import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions

/-! A proof delivery for the exact admitted finite-difference estimate.
Only canonical definitions are imported. The admitted canonical estimate,
factorial inversion and total-variation consequence are never invoked. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
universe u
namespace WP.V5.Local.Factorial.Proof
open WP.V5.Local.Factorial

variable {α : Type u} [MeasurableSpace α]

theorem abs_le_uniformNorm (F : BoundedBorelObservable (α := α))
    (q : Configuration α) : |F q| ≤ uniformNorm F := by
  have hb : BddAbove (Set.range fun p : Configuration α => |F p|) := by
    obtain ⟨C, hC⟩ := F.bounded
    exact ⟨C, by rintro x ⟨p, rfl⟩; exact hC p⟩
  exact le_csSup hb ⟨q, rfl⟩

/-- Exactly the type of canonical `Factorial.forwardDifference_bound`, without
an injectivity assumption or a selected upper bound replacing uniformNorm. -/
theorem forwardDifference_bound (F : BoundedBorelObservable (α := α))
    (j : ℕ) (a : Fin j → α) :
    |forwardDifference F j a| ≤ (2 : ℝ) ^ j * uniformNorm F := by
  classical
  unfold forwardDifference
  calc
    |∑ s ∈ (Finset.univ : Finset (Fin j)).powerset,
        (-1 : ℝ) ^ (j - s.card) * F ⟨s.image a⟩| ≤
        ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset,
          |(-1 : ℝ) ^ (j - s.card) * F ⟨s.image a⟩| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin j)).powerset, uniformNorm F := by
      apply Finset.sum_le_sum
      intro s _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        abs_le_uniformNorm F ⟨s.image a⟩
    _ = (2 : ℝ) ^ j * uniformNorm F := by
      simp only [Finset.sum_const, Finset.card_powerset, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end WP.V5.Local.Factorial.Proof
