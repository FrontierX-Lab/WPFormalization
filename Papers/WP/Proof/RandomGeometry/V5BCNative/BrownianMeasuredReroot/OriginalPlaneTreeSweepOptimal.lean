import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepReversal

/-! Of all equal-step geodesic meshes, choose one minimizing the number of
edges that are longer for the larger metric. This uses no uniqueness. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry

variable {A : Type*} (G : Geometry A)
variable {n : ℕ} {a : ℝ} {s t : A} {B : Finset ℕ}

def Reaches (n : ℕ) (a : ℝ) (s t : A) (B : Finset ℕ) : Prop :=
  ∀ p : G.Route n a s t, ∀ i < n, i ∉ B →
    G.Contact n a p.val i ∨ G.Contact n a (back n p.val) (n - 1 - i)

theorem optimal (ha : 0 < a) (p : G.Route n a s t) (hc : G.Reaches n a s t B) :
    ∃ x : G.Route n a s t, (G.broken x).card ≤ (B.card + 1) * 3 := by
  classical
  have h : ∃ m, ∃ x : G.Route n a s t, (G.broken x).card = m := ⟨_, p, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  have hmin (y : G.Route n a s t) : (G.broken x).card ≤ (G.broken y).card := by
    rw [hx]
    exact Nat.find_min' h ⟨y, rfl⟩
  refine ⟨x, Sweep.count (right := G.toRight) (left := G.toLeft) (n := n)
    (fun y e he => ((G.broken_iff y e).mp he).1) hmin ?_ ?_ ?_⟩
  · intro y i hi hb
    exact (hc y i hi hb).imp (G.forward ha) (G.backward ha)
  · intro y i hi hb hy
    rcases hc y i hi hb with h | h
    · exact G.forward ha h
    · have hdrop := G.contact_drop ha (G.back_steps y.property.2.2) h
      unfold back at hdrop
      rw [show n + 1 - (n - 1 - i + 2) = i by omega,
        show n + 1 - (n - 1 - i + 1) = i + 1 by omega] at hdrop
      exact False.elim (lt_asymm hdrop hy)
  · intro y i hi hb hy
    rcases hc y (n - 1 - i) (by omega) hb with h | h
    · have hdrop := G.contact_drop ha y.property.2.2 h
      unfold toLeft back at hy
      rw [show n + 1 - (i + 1) = n - 1 - i + 1 by omega,
        show n + 1 - i = n - 1 - i + 2 by omega] at hy
      exact False.elim (lt_asymm hdrop hy)
    · rw [show n - 1 - (n - 1 - i) = i by omega] at h
      exact G.backward ha h

theorem sum_bound (ha : 0 < a) (p : G.Route n a s t) (hc : G.Reaches n a s t B)
    (htri : ∀ x y z, G.D x z ≤ G.D x y + G.D y z) (hzero : ∀ x, G.D x x = 0)
    {r : ℝ} (hr : 0 ≤ r) (hm : ∀ x y, G.d x y ≤ a → G.D x y ≤ r) :
    G.D s t ≤ ((n : ℝ) + 1) * a + ((B.card : ℝ) + 1) * 3 * r := by
  classical
  obtain ⟨x, hx⟩ := G.optimal ha p hc
  let f (i : ℕ) := G.D (x.val i) (x.val (i + 1))
  have hsum (k : ℕ) : G.D (x.val 0) (x.val k) ≤ ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [sum_range_succ]
      exact (htri _ (x.val k) _).trans (add_le_add_left ih _)
  have h₀ := hsum (n + 1)
  rw [x.property.1, x.property.2.1] at h₀
  refine h₀.trans ?_
  calc
    _ ≤ ∑ i ∈ range (n + 1), (a + if i ∈ G.broken x then r else 0) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      split
      · exact (hm _ _ (x.property.2.2 i hi')).trans (le_add_of_nonneg_left ha.le)
      · next h =>
        rw [add_zero]
        exact le_of_not_gt fun h' => h ((G.broken_iff x i).mpr ⟨hi', h'⟩)
    _ = ((n : ℝ) + 1) * a + (G.broken x).card * r := by
      have he : (range (n + 1)).filter (fun i => i ∈ G.broken x) = G.broken x := by
        ext i
        rw [mem_filter, and_iff_right_iff_imp]
        exact fun h => mem_range.mpr (Nat.lt_succ_of_le ((G.broken_iff x i).mp h).1)
      rw [sum_add_distrib, ← sum_filter, he]
      simp
    _ ≤ _ := by
      have hc' : ((G.broken x).card : ℝ) ≤ ((B.card : ℝ) + 1) * 3 := by exact_mod_cast hx
      exact add_le_add_right (mul_le_mul_of_nonneg_right hc' hr) _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry
