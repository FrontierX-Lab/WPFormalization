import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowSelect
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

/-! The window selection applied to the actual critical size distribution.
Transfer a weighted estimate on finite forests to the same window of uniform
labelled plane trees. -/

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

theorem weighted_window_select
    (P : ℕ → ℕ → ℕ → ℕ → ℝ) (hP : ∀ m a k j, 0 ≤ P m a k j)
    (havg : ∀ a k, ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ window N, sizeMass m * P m a k j ≤ K * r ^ j / (N : ℝ) ^ 2) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ a k, ∃ K d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, P (φ n) a k j ≤ K * d ^ j := by
  let w (N m : ℕ) := 12 * (N : ℝ) ^ 2 * sizeMass m
  have hc : ∀ᶠ N in atTop, ∀ m ∈ window N, N ≤ m :=
    Eventually.of_forall fun _ _ hm =>
      (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (Finset.mem_Ico.mp hm).1
  refine window_select_of window w hc (fun _ _ => by unfold w sizeMass; positivity) ?_ P hP ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    simpa only [w, ← Finset.mul_sum] using sizeMass_window hN
  · intro a k
    obtain ⟨K, r, hr, hr', h⟩ := havg a k
    refine ⟨12 * K, r, hr, hr', ?_⟩
    filter_upwards [h] with j hj
    filter_upwards [hj, eventually_gt_atTop 0] with N hn hN
    simp only [w, mul_assoc, ← Finset.mul_sum]
    calc
      _ ≤ 12 * ((N : ℝ) ^ 2 * (K * r ^ j / (N : ℝ) ^ 2)) := by gcongr
      _ = _ := by field_simp

def originalForest (p : Σ n, PlaneLabelledTree n) := originalPlaneSpatialTree p.2

theorem originalForest_inj : Function.Injective originalForest := by
  rintro ⟨n, q⟩ ⟨m, q'⟩ h
  change originalPlaneSpatialTree q = originalPlaneSpatialTree q' at h
  have hnm := congrArg BinaryTree.numNodes h
  rw [original_size, original_size] at hnm
  subst m
  have he := originalPlaneSpatialContour_input_injective n
    (a₁ := q) (a₂ := q') (congrArg (fun t => originalPlaneSpatialContour t 0) h)
  rw [he]

def treeFrequency {m : ℕ} (S : Finset (PlaneLabelledTree m)) : ℝ :=
  (S.card : ℝ) / Fintype.card (PlaneLabelledTree m)

theorem tree_window (S : ∀ n, Finset (PlaneLabelledTree n)) (C : Finset ℕ)
    (P : Forest → Prop) (hs : ∀ n ∈ C, ∀ t ∈ S n, P (originalPlaneSpatialTree t)) :
    ∑ n ∈ C, sizeMass n * treeFrequency (S n) =
      ∑ t ∈ (C.sigma S).image originalForest, markedMass P t := by
  rw [Finset.sum_image originalForest_inj.injOn, Finset.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have h (q : PlaneLabelledTree n) (hq : q ∈ S n) :
      markedMass P (originalForest ⟨n, q⟩) = 1 / 12 ^ n := by
    simp [markedMass, originalForest, hs n hn q hq, treeWeight, original_size]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hc : (Fintype.card (PlaneLabelledTree n) : ℝ) ≠ 0 := by
    have : Nonempty (PlaneLabelledTree n) :=
      ⟨(uniformPlaneLabelledTree n).support_nonempty.choose⟩
    positivity
  rw [sizeMass, treeFrequency]
  field_simp

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
