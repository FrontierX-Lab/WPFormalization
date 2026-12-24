import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowBudget

/-! Simultaneous selection from a moving family of weighted finite windows.
The cost of every fixed constraint is eventually controlled. -/

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Window

def score (P : ℕ → ℕ → ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ a ∈ range n, ∑ k ∈ range n, ∑ j ∈ range n, P m a k j

theorem score_dominates {P : ℕ → ℕ → ℕ → ℕ → ℝ} (h : ∀ m a k j, 0 ≤ P m a k j)
    (m : ℕ) {a k j n : ℕ} (ha : a < n) (hk : k < n) (hj : j < n) :
    P m a k j ≤ score P n m := by
  have g (a k : ℕ) : 0 ≤ ∑ j ∈ range n, P m a k j :=
    Finset.sum_nonneg fun j _ => h m a k j
  refine le_trans (Finset.single_le_sum (f := P m a k) (fun j _ => h m a k j)
    (mem_range.mpr hj)) ?_
  refine le_trans (Finset.single_le_sum (f := fun k => ∑ j ∈ range n, P m a k j)
    (fun k _ => g a k) (mem_range.mpr hk)) ?_
  exact Finset.single_le_sum (f := fun a => ∑ k ∈ range n, ∑ j ∈ range n, P m a k j)
    (fun a _ => Finset.sum_nonneg fun k _ => g a k) (mem_range.mpr ha)

private theorem sum_linearity (C : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ C, w m * ∑ a ∈ range n, f m a =
      ∑ a ∈ range n, ∑ m ∈ C, w m * f m a := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem score_avg {q : ℕ → ℕ → ℝ} (hq : ∀ a k, 0 ≤ q a k)
    (C : Finset ℕ) (w : ℕ → ℝ) (P : ℕ → ℕ → ℕ → ℕ → ℝ) (n : ℕ)
    (hP : ∀ a ∈ range n, ∀ k ∈ range n, ∀ j ∈ range n,
      ∑ m ∈ C, w m * P m a k j ≤ budget q a k j) :
    ∑ m ∈ C, w m * score P n m ≤ 1 / 2 := by
  unfold score
  simp only [sum_linearity]
  exact le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun k hk =>
    Finset.sum_le_sum fun j hj => hP a ha k hk j hj) (budget_sum hq n)

theorem select_score (C : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hC : ∀ᶠ N in atTop, ∀ m ∈ C N, N ≤ m) (hw : ∀ N m, 0 ≤ w N m)
    (hw' : ∀ᶠ N in atTop, 1 ≤ ∑ m ∈ C N, w N m)
    (P : ℕ → ℕ → ℕ → ℕ → ℝ) (h : ∀ m a k j, 0 ≤ P m a k j)
    {q : ℕ → ℕ → ℝ} (hq : ∀ a k, 0 ≤ q a k)
    (hP : ∀ a k j, ∀ᶠ N in atTop, ∑ m ∈ C N, w N m * P m a k j ≤ budget q a k j) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ a k j, ∀ᶠ n in atTop, P (φ n) a k j ≤ 1 := by
  have hm (n : ℕ) : ∃ m, n ≤ m ∧ score P n m < 1 := by
    have ht : ∀ᶠ N in atTop, ∀ a ∈ range n, ∀ k ∈ range n, ∀ j ∈ range n,
        ∑ m ∈ C N, w N m * P m a k j ≤ budget q a k j :=
      (range n).eventually_all.mpr fun a _ =>
        (range n).eventually_all.mpr fun k _ =>
          (range n).eventually_all.mpr fun j _ => hP a k j
    obtain ⟨N, hn, hc, hu, hv⟩ :=
      ((eventually_ge_atTop n).and (hC.and (hw'.and ht))).exists
    by_contra! hb
    have hh : (∑ m ∈ C N, w N m) ≤ ∑ m ∈ C N, w N m * score P n m :=
      Finset.sum_le_sum fun m hm =>
        le_mul_of_one_le_right (hw N m) (hb m (hn.trans (hc m hm)))
    linarith only [hu, hh, score_avg hq (C N) (w N) P n hv]
  choose φ hφ hg using hm
  refine ⟨φ, tendsto_atTop_mono hφ tendsto_id, ?_⟩
  intro a k j
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop k, eventually_gt_atTop j]
    with n ha hk hj
  exact (score_dominates h (φ n) ha hk hj).trans (hg n).le

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Window
