import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatMass

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

private def atNat (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i _ => f (i + 1)) n

private theorem atNat_eq (f : ℕ → ℕ) (n : ℕ) : atNat f n = f n := by
  cases n <;> rfl

private def read (f : ℕ → ℕ → ℕ) (h i : ℕ) : ℕ :=
  atNat (fun j => atNat (f j) i) h

private theorem read_eq (f : ℕ → ℕ → ℕ) (h i : ℕ) : read f h i = f h i := by
  simp only [read, atNat_eq]

private def rbm (g N : ℕ) :=
  sn (fun h => sn (fun i => min (i + 1) (N - (i + 2) - 1) * read bn (h + 1) (i + 2) *
    read bn (g - (h + 1)) (N - (i + 2) + 1)) (N - 3)) (g - 1)

private def rwm (g N : ℕ) :=
  sn (fun h => sn (fun i => min (i + 1) (N - (i + 2) - 1) * read wn (h + 2) (i + 2) *
    read wn (g + 1 - (h + 2)) (N - (i + 2))) (N - 3)) (g - 2)

private def quick (g N : ℕ) : Prop :=
  45 * rbm g N + 320 * rwm g N ≤ 9 * H * lon g (3 * g - 1 - N) ∧
    25 * rbm g N ≤ 6 * H * lon g (3 * g - 1 - N)

private instance quickDec (g N : ℕ) : Decidable (quick g N) := by
  unfold quick
  infer_instance

private theorem quick_eq (g N : ℕ) : quick g N ↔ ok g N := by
  simp only [ok, quick, rbm, rwm, bmn, wmn, read_eq]

def row (g : ℕ) : Prop := ∀ i : Fin (3 * g - 4), quick g (i.val + 4)

instance rowDec (g : ℕ) : Decidable (row g) := by
  unfold row
  infer_instance

theorem row_ok {g N : ℕ} (r : row g) (hn : 4 ≤ N) (hl : N ≤ 3 * g - 1) : ok g N := by
  have e := r ⟨N - 4, by omega⟩
  change quick g (N - 4 + 4) at e
  rw [Nat.sub_add_cancel hn] at e
  exact (quick_eq g N).mp e

theorem row11 : row 11 := by decide +kernel

theorem row12 : row 12 := by decide +kernel

theorem row13 : row 13 := by decide +kernel

theorem row14 : row 14 := by decide +kernel

theorem row15 : row 15 := by decide +kernel

theorem row16 : row 16 := by decide +kernel

theorem row17 : row 17 := by decide +kernel

theorem row18 : row 18 := by decide +kernel

theorem row19 : row 19 := by decide +kernel

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
