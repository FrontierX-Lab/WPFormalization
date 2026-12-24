import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMerge

/-! Integration over the triangle of admissible lengths and the two new labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def OddPair (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (r : ι → ℝ) (u v : ι → ℕ), ∀ t s,
    f t s = ∑ i ∈ I, r i * (D (u i) t * D (v i) s)

theorem triangle_sum {ι : Type} (I : Finset ι) (r : ι → ℝ) (u v : ι → ℕ) (x : ℝ) :
    triangle x (fun t s => ∑ i ∈ I, r i * (D (u i) t * D (v i) s)) =
      ∑ i ∈ I, r i * D (u i + v i + 2) x := by
  have he (t : ℝ) :
      gap (x - t) (fun s => ∑ i ∈ I, r i * (D (u i) t * D (v i) s)) =
        ∑ i ∈ I, r i * (D (u i) t * D (v i + 1) (x - t)) := by
    simp only [← mul_assoc]
    exact gap_sum I (fun i => r i * D (u i) t) v _
  simp only [triangle, he]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => r i * (D (u i) t * D (v i + 1) (x - t)))
    (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, ← triangle_D]
  simp only [triangle, gap_const, gap_D]

theorem triangle_index (a u v : ℕ) :
    pick a (D (u + v + 2)) = ∑ k ∈ Finset.range (a - 1),
      pick k (D u) * pick (a - 2 - k) (D v) := by
  simp only [pick_D]
  by_cases h : u < a - 1
  · rw [Finset.sum_eq_single_of_mem u (Finset.mem_range.mpr h)]
    · simp [show u + v + 2 = a ↔ v = a - 2 - u by omega]
    · intro k _ hk
      simp [Ne.symm hk]
  · rw [Finset.sum_eq_zero]
    · simp [show u + v + 2 ≠ a by omega]
    · intro k hk
      have : k < a - 1 := Finset.mem_range.mp hk
      simp [show u ≠ k by omega]

theorem OddPair.extract {f : ℝ → ℝ → ℝ} (hf : OddPair f) (a : ℕ) :
    pick a (fun x => triangle x f) = ∑ k ∈ Finset.range (a - 1),
      pick (a - 2 - k) (fun s => pick k (fun t => f t s)) := by
  obtain ⟨ι, I, r, u, v, h⟩ := hf
  have he : f = (fun t s => ∑ i ∈ I, r i * (D (u i) t * D (v i) s)) :=
    funext fun t => funext (h t)
  rw [he]
  simp only [triangle_sum]
  have H (a : ℕ) (s : ℝ) :
      pick a (fun t => ∑ i ∈ I, r i * (D (u i) t * D (v i) s)) =
        ∑ i ∈ I, r i * (pick a (D (u i)) * D (v i) s) := by
    rw [pick_sum a I (fun i t => r i * (D (u i) t * D (v i) s))]
    simp only [pick_const, pick_factor]
  rw [pick_sum a I (fun i x => r i * D (u i + v i + 2) x)]
  simp only [H, pick_const, triangle_index, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pick_sum _ I (fun i s => r i * (pick k (D (u i)) * D (v i) s))]
  simp only [pick_const]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
