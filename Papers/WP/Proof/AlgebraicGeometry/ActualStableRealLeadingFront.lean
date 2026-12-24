import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingShift

/-! Finite expansion at the first boundary and the two labels of a pair of pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def front (g k : ℕ) (L : List ℝ) := pick k fun x => W g (x :: L)

theorem extract_front (g k : ℕ) (d : List ℕ) :
    extract d (front g k) = weight g (k :: d) := extract_W g (k :: d)

theorem expand_front (g B : ℕ) (L : List ℝ) (t : ℝ)
    (hB : WP.dimension g (L.length + 1) ≤ B) :
    W g (t :: L) = ∑ k ∈ Finset.range (B + 1), front g k L * D k t := by
  simp only [front, W, List.length_cons]
  let I := rows g (L.length + 1)
  let f (d : List ℕ) (x : ℝ) := weight g d * block d (x :: L)
  change (∑ d ∈ I, f d t) =
    ∑ k ∈ Finset.range (B + 1), (pick k fun x => ∑ d ∈ I, f d x) * D k t
  simp_rw [pick_sum _ I f, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs : d.sum ≤ B := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    rw [List.sum_ofFn]
    exact ((WP.mem_degreeTuples_iff _ _ _).mp he).trans hB
  cases d with
  | nil => have hl := rows_length hd; simp at hl
  | cons j d =>
    have hj : j < B + 1 := by simp only [List.sum_cons] at hs; omega
    simp only [f, block_cons, pick_const, pick_factor, pick_D]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp only [↓reduceIte, one_mul]
      ring
    · intro k _ hne
      simp [Ne.symm hne]

theorem pick_merge (a b k : ℕ) (ha : 1 ≤ a) :
    pick b (fun y => pick a fun x => pair x y (D k)) =
      ((2 : ℝ) * b + 1) * pick (a + b - 1) (D k) := by
  simp only [pick_pair, pick_D]
  by_cases h : a ≤ k + 1
  · simp only [h, ↓reduceIte, pick_const, pick_D]
    by_cases e : k + 1 - a = b
    · rw [e, ite_eq_left rfl, ite_eq_left (by omega : k = a + b - 1)]
    · simp [e, show k ≠ a + b - 1 by omega]
  · simp only [h, ↓reduceIte, show k ≠ a + b - 1 by omega, mul_zero]
    exact (pick b).map_zero

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
