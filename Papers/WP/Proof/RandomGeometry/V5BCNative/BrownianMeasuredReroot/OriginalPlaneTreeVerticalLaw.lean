import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalWindow

/-! A criterion on the original finite samples only. The critical weight
is used on one size window at a time. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

private theorem along_cost {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {A : ℝ} {k : ℕ} {B : ℕ → ℕ} {T τ K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      verticalCost (φ n) A k j (B j) (T * τ ^ j) ≤ K * c ^ j) :
    ∀ᶠ j : ℕ in atTop, ∃ b : ℕ, ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      empirical (φ n - 1) {x | verticalFailure A k j b (T * τ ^ j) l (φ n - 1) x} ≤
        (2 * max K 0) * c ^ j := by
  filter_upwards [h] with j hj
  refine ⟨B j, ?_⟩
  filter_upwards [h, eventually_ge_atTop j] with l hl hlj
  filter_upwards [hj, hl, hφ.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃
  have hu (i : ℕ) (hi : j ≤ i) : K * c ^ i ≤ max K 0 * c ^ j :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_of_le_one hc hc'.le hi)
      (by positivity) (le_max_right _ _)
  refine (failure_combine (k := k) (A := A) (j := j) (l := l) h₃ B
    (fun i => T * τ ^ i)).trans ?_
  rw [mul_assoc, two_mul]
  exact add_le_add (h₁.trans (hu j le_rfl)) (h₂.trans (hu l hlj))

def verticalWindows : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ (B : ℕ → ℕ) (T τ K r : ℝ),
    0 < τ ∧ τ < 2 ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ window N, sizeMass m * verticalProbability m A k j (B j) (T * τ ^ j) ≤
        K * r ^ j / (N : ℝ) ^ 2

theorem published_minimum_of_vertical_windows (h : verticalWindows) :
    PublishedBrownianMinimumDistanceLaw := by
  choose B T τ K r H using fun A k : ℕ => h (A + 1) (by omega) (k + 1) (by omega)
  obtain ⟨φ, hφ, hr⟩ := weighted_window_select
    (fun m A k j => verticalCost m (A + 1 : ℕ) (k + 1) j (B A k j) (T A k * τ A k ^ j))
    (fun _ _ _ _ => verticalCost_nonneg _ _ _ _ _ _)
    (fun A k => vertical_cost_rate (H A k).2.2.1 (H A k).2.2.2.1 (H A k).2.2.2.2)
  have htop : Tendsto (fun n => φ n - 1) atTop atTop :=
    tendsto_atTop.2 fun k => (hφ.eventually (eventually_ge_atTop (k + 1))).mono fun n hn =>
      Nat.le_sub_of_add_le hn
  have ht : IsCompact (closure (range planeTripleLaw)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply planeTriple_tight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self _
  obtain ⟨μ, _, ψ, hψ, hμ⟩ := ht.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := planeTripleLaw) (φ n - 1)))
  apply published_minimum_of_verticalRate (htop.comp hψ.tendsto_atTop) hμ
  intro A hA k hk
  obtain ⟨L, c, h₀, h₁, hrate⟩ := hr (A - 1) (k - 1)
  rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hk] at hrate
  refine ⟨T (A - 1) (k - 1), τ (A - 1) (k - 1), 2 * max L 0, c,
    (H _ _).1, (H _ _).2.1, by positivity, h₀, h₁, ?_⟩
  filter_upwards [along_cost hφ h₀ h₁ hrate] with j hj
  obtain ⟨b, hb⟩ := hj
  refine ⟨b, ?_⟩
  filter_upwards [hb] with l hl
  exact hψ.tendsto_atTop.eventually hl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
