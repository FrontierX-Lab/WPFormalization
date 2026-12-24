import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointArms
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepApply

/-! Re-express a missed return as a geodesic star in a single code.
The long central mesh runs from zero to a minimum of the head, while
the third arm ends at an independent sampled point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison LimitComparison.Sweep

def Avoids (q : Observation) (n i : ℕ) (a : ℝ) (y : ℕ → I) (z : ℝ → I) : Prop :=
  ∀ k : ℕ, i < k → k < n → ∀ r : ℝ, 0 ≤ r → r ≤ a →
    let b := ((k - i : ℕ) : ℝ) * a + r
    b ≤ q.1.2 (z 0, q.2) →
      ¬(q.1.2 (y (k + 1), z b) ≤ r ∧ q.1.2 (z b, y (k + 2)) ≤ a - r)

def star (n i : ℕ) : Set Observation :=
  {q | ∃ (y : ℕ → I) (z : ℝ → I) (a : ℝ), 0 < a ∧ y 0 = 0 ∧
    q.1.1.2 (y (n + 1)) = -pathNegativeMinimum q.1.1.2 ∧
    ((n : ℝ) + 1) * a = depth q.1.1.2 ∧ (∀ j ≤ n, q.1.2 (y j, y (j + 1)) ≤ a) ∧
    z 0 = y (i + 1) ∧
    (∀ r, 0 ≤ r → r ≤ q.1.2 (z 0, q.2) →
      q.1.2 (z r, q.2) = q.1.2 (z 0, q.2) - r) ∧
    (∀ r t, 0 ≤ r → r ≤ t → t ≤ q.1.2 (z 0, q.2) → q.1.2 (z r, z t) = t - r) ∧
    Avoids q n i a y z ∧ Avoids q n (n - 1 - i) a (Geometry.back n y) z}

variable {p q : Observation} {G : I → I → Prop} {n i : ℕ} {a : ℝ}

private theorem avoids_of_not_meets (h : Correspondence p q G) (hp : MetricBounds p.1)
    (ha : 0 < a) {x y : ℕ → I} (hxy : ∀ j, G (x j) (y j))
    {X Y : ℝ → I} (hA : Arm p q G (x (i + 1)) (y (i + 1)) X Y)
    (hno : ¬Meets p.1 n a x i) : Avoids q n i a y Y := by
  intro k hik hkn r hr hr' b hb hc
  rw [hA.2.1] at hb
  have hb₀ : 0 ≤ b := by unfold b; positivity
  obtain ⟨he, hd, _⟩ := hA.2.2.2.2 0 b le_rfl hb₀ hb
  rw [sub_zero] at he hd
  apply hno
  refine ⟨k, hik, hkn, r, X b, hr, hr', ?_, ?_, ?_⟩
  · rw [h.2.2.2.1 _ _ _ _ (hxy (k + 1)) (hA.2.2.1 b)]
    exact hc.1
  · rw [h.2.2.2.1 _ _ _ _ (hA.2.2.1 b) (hxy (k + 2))]
    exact hc.2
  exact ⟨X 0, X b, by rw [hA.1, hp.2.1], (hp.2.1 _).le, he, hd⟩

theorem star_of_missed (h : Correspondence p q G) (hp : MetricBounds p.1)
    (hq : MetricBounds q.1) (hi : i < n) (hm : p ∈ missed n i) : q ∈ star n i := by
  obtain ⟨x, a, ha, h₀, hn, hd, hx, hr, hl⟩ := hm
  have hy (j : ℕ) : ∃ u, G (x j) u ∧ (j = 0 → u = 0) := by
    by_cases hj : j = 0
    · exact ⟨0, by rw [hj, h₀]; exact h.1, fun _ => rfl⟩
    obtain ⟨u, hu⟩ := h.2.1 (x j)
    exact ⟨u, hu, fun he => (hj he).elim⟩
  choose y hxy hy₀ using hy
  obtain ⟨X, Y, hA⟩ := h.exists_arm hp hq (hxy (i + 1))
  refine ⟨y, Y, a, ha, hy₀ 0 rfl, ?_, hd.trans (h.depth_eq hp).symm, ?_,
    hA.2.1, ?_, ?_, avoids_of_not_meets h hp ha hxy hA hr, ?_⟩
  · have he := h.symm.label_eq hp (hxy (n + 1))
    rw [hn, hp.2.1] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro j hj
    rw [← h.2.2.2.1 _ _ _ _ (hxy j) (hxy (j + 1))]
    exact hx j hj
  · rw [hA.2.1]
    exact hA.2.2.2.1
  · rw [hA.2.1]
    exact fun r t hu hv hw => (hA.2.2.2.2 r t hu hv hw).2.2
  have hback (j : ℕ) : G (Geometry.back n x j) (Geometry.back n y j) :=
    hxy (n + 1 - j)
  refine avoids_of_not_meets h hp ha hback (X := X) ?_ hl
  unfold Geometry.back
  rw [show n + 1 - (n - 1 - i + 1) = i + 1 by omega]
  exact hA

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
