import Papers.WP.Proof.Geometry.DeterminantGeometry
import Mathlib.Geometry.Polygon.Basic

noncomputable section
open Set

namespace WP.Geometry.EuclideanConvexFan

/-- Every vertex other than the endpoints lies strictly to the left of each
oriented cyclic edge. No decomposition or area assertion is included. -/
def StrictConvexCycle {n : ℕ} (p : Fin n → ℂ) : Prop :=
  ∀ i j, j ≠ i → j ≠ finRotate n i → 0 < orient (p i) (p (finRotate n i)) (p j)

def fanTriangle {m : ℕ} (p : Fin (m + 3) → ℂ) (i : Fin (m + 1)) : Set ℂ :=
  convexHull ℝ {p 0, p i.castSucc.succ, p i.succ.succ}

theorem rotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem edge_orient_nonneg {n : ℕ} {p : Fin n → ℂ} (hp : StrictConvexCycle p)
    (i j : Fin n) : 0 ≤ orient (p i) (p (finRotate n i)) (p j) := by
  by_cases h₁ : j = i
  · subst j
    simp
  by_cases h₂ : j = finRotate n i
  · rw [h₂]
    simp
  exact (hp i j h₁ h₂).le

theorem hull_edge_nonneg {n : ℕ} {p : Fin n → ℂ} (hp : StrictConvexCycle p)
    (i : Fin n) {z : ℂ} (hz : z ∈ convexHull ℝ (range p)) :
    0 ≤ orient (p i) (p (finRotate n i)) z := by
  apply convexHull_orient_nonneg (p i) (p (finRotate n i)) (range p) _ z hz
  rintro _ ⟨j, rfl⟩
  exact edge_orient_nonneg hp i j

theorem fan_orientation_pos {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (i : Fin (m + 1)) :
    0 < orient (p 0) (p i.castSucc.succ) (p i.succ.succ) := by
  have h₁ : (0 : Fin (m + 3)) ≠ i.succ.castSucc := by
    intro he
    have h := congrArg Fin.val he
    simp at h
  have h₂ : (0 : Fin (m + 3)) ≠ finRotate (m + 3) i.succ.castSucc := by
    rw [rotate_castSucc]
    exact Fin.succ_ne_zero _ |>.symm
  have hh := hp i.succ.castSucc 0 h₁ h₂
  rw [rotate_castSucc] at hh
  change 0 < orient (p i.castSucc.succ) (p i.succ.succ) (p 0) at hh
  rwa [← orient_cyclic (p 0) (p i.castSucc.succ) (p i.succ.succ)] at hh

/-- A finite real list starting nonnegative and ending nonpositive has an
adjacent pair with those signs. No monotonicity is assumed. -/
theorem exists_adjacent_sign_change {m : ℕ} (f : Fin (m + 2) → ℝ)
    (h₀ : 0 ≤ f 0) (hlast : f (Fin.last (m + 1)) ≤ 0) :
    ∃ i : Fin (m + 1), 0 ≤ f i.castSucc ∧ f i.succ ≤ 0 := by
  induction m with
  | zero => exact ⟨0, h₀, hlast⟩
  | succ m ih =>
    by_cases h₁ : f (0 : Fin (m + 2)).succ ≤ 0
    · exact ⟨0, h₀, h₁⟩
    · have ht : 0 ≤ f (0 : Fin (m + 2)).succ := le_of_lt (lt_of_not_ge h₁)
      obtain ⟨i, hi₀, hi₁⟩ := ih (fun j => f j.succ) ht hlast
      exact ⟨i.succ, hi₀, hi₁⟩

theorem convexHull_subset_fan {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) :
    convexHull ℝ (range p) ⊆ ⋃ i : Fin (m + 1), fanTriangle p i := by
  intro z hz
  let f : Fin (m + 2) → ℝ := fun j => orient (p 0) (p j.succ) z
  have h₀ : 0 ≤ f 0 := by
    have hh := hull_edge_nonneg hp 0 hz
    simpa only [f, Fin.succ_zero_eq_one, finRotate_apply_zero] using hh
  have hlast : f (Fin.last (m + 1)) ≤ 0 := by
    have hh := hull_edge_nonneg hp (Fin.last (m + 2)) hz
    rw [finRotate_last, orient_reverse] at hh
    exact neg_nonneg.mp hh
  obtain ⟨i, hi₀, hi₁⟩ := exists_adjacent_sign_change f h₀ hlast
  apply mem_iUnion.mpr
  refine ⟨i, triangle_of_orient _ _ _ z (fan_orientation_pos hp i) hi₀ ?_ ?_⟩
  · have hh := hull_edge_nonneg hp i.succ.castSucc hz
    rwa [rotate_castSucc] at hh
  · rw [orient_reverse]
    exact neg_nonneg.mpr hi₁

theorem fan_subset_convexHull {m : ℕ} (p : Fin (m + 3) → ℂ) (i : Fin (m + 1)) :
    fanTriangle p i ⊆ convexHull ℝ (range p) := by
  apply convexHull_mono
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact mem_range_self 0
  · exact mem_range_self i.castSucc.succ
  · exact mem_range_self i.succ.succ

theorem convexHull_eq_fan {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) :
    convexHull ℝ (range p) = ⋃ i : Fin (m + 1), fanTriangle p i := by
  apply Subset.antisymm (convexHull_subset_fan hp)
  exact iUnion_subset (fan_subset_convexHull p)

end WP.Geometry.EuclideanConvexFan
