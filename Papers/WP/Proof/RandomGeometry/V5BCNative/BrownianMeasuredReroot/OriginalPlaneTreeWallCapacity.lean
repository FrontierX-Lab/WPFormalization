import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallGraft

/-! Critical mass of arbitrary predicates on finite ordered trees.
Truncated realizations converge without any measurability assumptions. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def amount (P : Forest → Prop) := ∑' t : Forest, markedMass P t

theorem marked_sum (P : Forest → Prop) : HasSum (markedMass P) (amount P) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun t => marked_nonneg P t) ?_ treeWeight_sum.summable
  intro t
  unfold markedMass
  split
  · exact le_rfl
  · exact (treeWeight_pos t).le

theorem amount_nonneg (P : Forest → Prop) : 0 ≤ amount P :=
  tsum_nonneg fun t => marked_nonneg P t

theorem amount_mono {P Q : Forest → Prop} (h : ∀ t, P t → Q t) : amount P ≤ amount Q := by
  classical
  refine (marked_sum P).summable.tsum_le_tsum ?_ (marked_sum Q).summable
  intro t
  by_cases ht : P t
  · simp [markedMass, ht, h t ht]
  · simpa [markedMass, ht] using marked_nonneg Q t

theorem amount_disjoint {P Q : Forest → Prop} (h : ∀ t, P t → ¬ Q t) :
    amount P + amount Q = amount (fun t => P t ∨ Q t) := by
  classical
  refine HasSum.unique (((marked_sum P).add (marked_sum Q)).congr_fun ?_) (marked_sum _)
  intro t
  by_cases ht : P t
  · simp [markedMass, ht, h t ht]
  · simp [markedMass, ht]

theorem amount_finite {P : Forest → Prop} (F : Finset Forest) (h : ∀ t ∈ F, P t) :
    (∑ t ∈ F, treeWeight t) ≤ amount P := by
  calc
    _ = ∑ t ∈ F, markedMass P t := Finset.sum_congr rfl fun t ht => by simp [markedMass, h t ht]
    _ ≤ _ := (marked_sum P).summable.sum_le_tsum _ fun t _ => marked_nonneg P t

open _root_.Classical in
def selects (P : Forest → Prop) (n : ℕ) := (trees n).filter P

theorem selects_spec {P : Forest → Prop} {n : ℕ} {t : Forest} (h : t ∈ selects P n) : P t := by
  classical
  exact (Finset.mem_filter.mp h).2

theorem selects_sum (P : Forest → Prop) :
    Tendsto (fun n => ∑ t ∈ selects P n, treeWeight t) atTop (𝓝 (amount P)) := by
  have h : Tendsto (fun F : Finset Forest => ∑ t ∈ F, markedMass P t) atTop (𝓝 (amount P)) :=
    marked_sum P
  simpa only [Function.comp_def, selects, Finset.sum_filter, markedMass] using
    h.comp Visibility.cofinal

theorem amount_floor (x y : ℤ) :
    amount (fun t => y < floorLabel t x) = base (x - y - 1) := by
  refine HasSum.unique (marked_sum _) ((floor_mass (x - y)).congr_fun ?_)
  intro t
  rw [sub_eq_add_neg, floor_shift]
  unfold markedMass
  split_ifs <;> first | rfl | omega

theorem amount_hit (x y : ℤ) :
    amount (fun t => floorLabel t x ≤ y) = hitMass (x - y) := by
  refine HasSum.unique (marked_sum _) ((hit_mass (x - y)).congr_fun ?_)
  intro t
  rw [sub_eq_add_neg, floor_shift]
  unfold markedMass
  split_ifs <;> first | rfl | omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
