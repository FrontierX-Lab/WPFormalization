import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcWindow

/-! A finite mesh joining two small endpoint neighbourhoods. Away
from a controlled set of edges the distance differs from the label
drop, in one of the two directions, by a bounded integer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison
variable (n : ℕ) (x : Input n)

def spanLength : ℝ := graphD n x (readVertex n x 0) x.2.1

def falls (B : ℕ) (v u : x.1.Point) : Prop :=
  let c := (originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour
  (c.successorGraph.dist v u : ℤ) + c.pointedLabel u - c.pointedLabel v ≤ B

def verticalMesh (A : ℝ) (k j B : ℕ) (T : ℝ) : Prop :=
  let D := spanLength n x
  let f := readVertex n x
  let step := scale (n + 1)
  A⁻¹ ≤ D → D ≤ A → ∃ (s : ℕ → I) (bad : Finset ℕ),
    (bad.card : ℝ) ≤ T ∧
    graphD n x (f 0) (f (s 0)) ≤ 2 * A / 2 ^ k + 4 * step ∧
    graphD n x (f (s (2 ^ j))) x.2.1 ≤ 2 * A / 2 ^ k + 4 * step ∧
    ∀ i < 2 ^ j, graphD n x (f (s i)) (f (s (i + 1))) ≤ D / 2 ^ j + 4 * step ∧
      (i ∉ bad → falls n x B (f (s i)) (f (s (i + 1))) ∨
        falls n x B (f (s (i + 1))) (f (s i)))

def verticalFailure (A : ℝ) (k j B : ℕ) (T : ℝ) : Test := fun l n x =>
  ¬controlled (Nat.succ_pos n) x.1.1 (tolerance l) ∨ ¬verticalMesh n x A k j B T

def limited (p : Observation) (A : ℝ) (j : ℕ) (R : ℝ) : Prop :=
  ∀ s t : I, p.1.2 (s, t) ≤ 4 * A / 2 ^ j → dist (proj p.1 s) (proj p.1 t) ≤ R

def largeDifference (A : ℝ) (k j : ℕ) (T R S : ℝ) : Set Observation :=
  {p | A⁻¹ < p.1.2 (0, p.2) ∧ p.1.2 (0, p.2) < A ∧ limited p A k R ∧ limited p A j S ∧
    p.1.2 (0, p.2) + 2 * R + T * S < dist (proj p.1 0) (proj p.1 p.2)}

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

theorem sum_vertical_mesh {X : Type*} [PseudoMetricSpace X]
    (v : ℕ → X) (l r : X) {j : ℕ} {R S T a : ℝ} {bad : Finset ℕ}
    (hS : 0 ≤ S) (ha : 0 ≤ a) (ht : (bad.card : ℝ) ≤ T)
    (hl : dist l (v 0) ≤ R) (hr : dist (v (2 ^ j)) r ≤ R)
    (h : ∀ i < 2 ^ j, dist (v i) (v (i + 1)) ≤ S ∧
      (i ∉ bad → dist (v i) (v (i + 1)) ≤ a)) :
    dist l r ≤ (2 : ℝ) ^ j * a + 2 * R + T * S := by
  classical
  have hx (i : ℕ) (hi : i ∈ Finset.range (2 ^ j)) :
      dist (v i) (v (i + 1)) ≤ a + if i ∈ bad then S else 0 := by
    obtain ⟨h₁, h₂⟩ := h i (Finset.mem_range.mp hi)
    split
    · exact h₁.trans (le_add_of_nonneg_left ha)
    · next h₀ => simpa using h₂ h₀
  have hs := (dist_le_range_sum_dist v (2 ^ j)).trans (Finset.sum_le_sum hx)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hs
  have hn : ((Finset.filter (· ∈ bad) (Finset.range (2 ^ j))).card : ℝ) ≤ T :=
    (Nat.cast_le.mpr (Finset.card_le_card fun _ hh => (Finset.mem_filter.mp hh).2)).trans ht
  push_cast at hs
  linarith only [hl, hr, hs, mul_le_mul_of_nonneg_right hn hS,
    dist_triangle l (v 0) (v (2 ^ j)), dist_triangle l (v (2 ^ j)) r]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
