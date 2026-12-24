import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Corrected
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Literal finite maximum and the source's pointwise square-tail bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryMaximum

def maxAbs (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  Nat.rec 0 (fun k r => max r |x k|) m

lemma maxAbs_zero (x : ℕ → ℝ) : maxAbs 0 x=0 := rfl
lemma maxAbs_succ (m : ℕ) (x : ℕ → ℝ) : maxAbs (m+1) x=max (maxAbs m x) |x m| := rfl

lemma maxAbs_nonneg (m : ℕ) (x : ℕ → ℝ) : 0 ≤ maxAbs m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

lemma maxAbs_mem (m : ℕ) (x : ℕ → ℝ) :
    maxAbs m x=0 ∨ ∃ i < m, maxAbs m x=|x i| := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    by_cases h : |x m| ≤ maxAbs m x
    · rw [maxAbs_succ,max_eq_left h]
      exact ih.imp_right (fun ⟨i,hi,he⟩ => ⟨i,by omega,he⟩)
    · exact Or.inr ⟨m,by omega,by rw [maxAbs_succ,max_eq_right (le_of_not_ge h)]⟩

lemma abs_le_maxAbs (m : ℕ) (x : ℕ → ℝ) (i : ℕ) (hi : i < m) : |x i| ≤ maxAbs m x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [maxAbs_succ]
    by_cases he : i=m
    · subst i;exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

lemma maxAbs_le (m : ℕ) (x : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i < m, |x i| ≤ C) : maxAbs m x ≤ C := by
  rcases maxAbs_mem m x with he|⟨i,hi,he⟩
  · rw [he];exact hC
  · rw [he];exact h i hi

lemma maxAbs_eq_sSup (m : ℕ) (x : ℕ → ℝ) :
    maxAbs m x=sSup (insert 0 ((fun i => |x i|) '' (↑(Finset.range m) : Set ℕ))) := by
  let S : Set ℝ := insert 0 ((fun i => |x i|) '' (↑(Finset.range m) : Set ℕ))
  have hs : S.Finite := ((Finset.range m).finite_toSet.image _).insert _
  have h0 : (0 : ℝ)∈S := mem_insert _ _
  apply le_antisymm
  · apply maxAbs_le m x (le_csSup hs.bddAbove h0)
    intro i hi
    exact le_csSup hs.bddAbove (mem_insert_of_mem _ (mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  · apply csSup_le ⟨0,h0⟩
    intro r hr
    rcases hr with rfl|⟨i,hi,rfl⟩
    · exact maxAbs_nonneg m x
    · exact abs_le_maxAbs m x i (Finset.mem_range.mp hi)

lemma maxAbs_square_le_sum (m : ℕ) (x : ℕ → ℝ) :
    (maxAbs m x)^2 ≤ ∑ i ∈ Finset.range m, (x i)^2 := by
  rcases maxAbs_mem m x with he|⟨i,hi,he⟩
  · rw [he,zero_pow (by norm_num : (2 : ℕ)≠0)]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · rw [he,sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi)

lemma maxAbs_square_tail (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (maxAbs m x)^2 ≤ r^2+∑ i ∈ Finset.range m, if r < |x i| then (x i)^2 else 0 := by
  have hS : 0 ≤ ∑ i ∈ Finset.range m, if r < |x i| then (x i)^2 else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  rcases maxAbs_mem m x with he|⟨i,hi,he⟩
  · rw [he];nlinarith [sq_nonneg r]
  · rw [he,sq_abs]
    by_cases h : r < |x i|
    · have ht : (x i)^2 ≤ ∑ j ∈ Finset.range m, if r < |x j| then (x j)^2 else 0 := by
        have hs := Finset.single_le_sum
          (s:=Finset.range m) (f:=fun j => if r < |x j| then (x j)^2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hi)
        simpa only [ite_eq_left h] using hs
      nlinarith [sq_nonneg r]
    · have hh : |x i| ≤ r := le_of_not_gt h
      nlinarith [sq_abs (x i),abs_nonneg (x i)]

lemma measurable_maxAbs {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (m : ℕ) :
    Measurable (fun ω => maxAbs m (fun i => X i ω)) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih => exact ih.max (hX m).abs

end WP.V5.Brownian.BC.StationaryMaximum
