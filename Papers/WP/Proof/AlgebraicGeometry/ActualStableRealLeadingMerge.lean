import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFront

/-! The signed one-cuff integral contributes the labelled merging term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

@[fun_prop] theorem continuous_D (k : ℕ) : Continuous (D k) := continuous_M _

theorem gap_sum {ι : Type} (I : Finset ι) (r : ι → ℝ) (k : ι → ℕ) (x : ℝ) :
    gap x (fun t => ∑ i ∈ I, r i * D (k i) t) =
      ∑ i ∈ I, r i * D (k i + 1) x := by
  simp only [gap, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => r i * D (k i) t * (x - t))
    (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact Finset.sum_congr rfl fun i _ =>
    (gap_const x (r i) (D (k i))).trans (congrArg _ (gap_D _ _))

theorem pair_front (g B : ℕ) (L : List ℝ) (x y : ℝ)
    (hB : WP.dimension g (L.length + 1) ≤ B) :
    pair x y (fun t => W g (t :: L)) =
      ∑ k ∈ Finset.range (B + 1), pair x y (D k) * front g k L := by
  have he (z : ℝ) : gap z (fun t => W g (t :: L)) =
      ∑ k ∈ Finset.range (B + 1), front g k L * D (k + 1) z := by
    rw [show (fun t => W g (t :: L)) =
        (fun t => ∑ k ∈ Finset.range (B + 1), front g k L * D k t)
      from funext fun t => expand_front g B L t hB]
    exact gap_sum _ (fun k => front g k L) (fun k => k) _
  rw [pair, he, he, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pair, gap_D, gap_D]
  ring

def merge (g j : ℕ) (x : ℝ) (L : List ℝ) :=
  pair x L[j]! fun t => W g (t :: L.eraseIdx j)

theorem extract_merge (g a : ℕ) (d : List ℕ) (j : ℕ) (hj : j < d.length) (ha : 1 ≤ a) :
    extract d (fun L => pick a (fun x => merge g j x L)) =
      ((2 : ℝ) * d[j]! + 1) * weight g ((a + d[j]! - 1) :: d.eraseIdx j) := by
  let B := WP.dimension g d.length + (a + d[j]! - 1)
  let I := Finset.range (B + 1)
  let F (k : ℕ) (y : ℝ) := pick a (fun x => pair x y (D k))
  let A (k : ℕ) (L : List ℝ) := F k L[j]! * front g k (L.eraseIdx j)
  have H (L : List ℝ) (hl : L.length = d.length) :
      pick a (fun x => merge g j x L) = ∑ k ∈ I, A k L := by
    have hb : WP.dimension g ((L.eraseIdx j).length + 1) ≤ B := by
      rw [List.length_eraseIdx_of_lt (by omega : j < L.length), hl,
        Nat.sub_add_cancel (by omega)]
      exact Nat.le_add_right _ _
    simp only [merge, pair_front g B _ _ _ hb]
    rw [pick_sum a I (fun k x => pair x L[j]! (D k) * front g k (L.eraseIdx j))]
    exact Finset.sum_congr rfl fun k _ => pick_factor _ _ (fun x => pair x L[j]! (D k))
  rw [extract_congr _ (fun L hl _ => H L hl), extract_sum _ I A]
  have Hk (k : ℕ) : extract d (A k) =
      ((2 : ℝ) * d[j]! + 1) * pick (a + d[j]! - 1) (D k) *
        weight g (k :: d.eraseIdx j) := by
    unfold A F
    rw [extract_erase _ _ hj (fun y => pick a fun x => pair x y (D k)) (front g k),
      pick_merge _ _ _ ha, extract_front]
  rw [Finset.sum_eq_single_of_mem (a + d[j]! - 1)
    (show a + d[j]! - 1 ∈ I from Finset.mem_range.mpr (by unfold B; omega))]
  · simp [Hk, pick_D]
  · intro k _ hne
    simp only [Hk, pick_D, hne, ↓reduceIte, mul_zero, zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
