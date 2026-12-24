import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalOptimal

/-! Charge each excluded end block as one jump using the coarser modulus. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry

variable {A : Type*} (G : Geometry A)
variable {n m : ℕ} {a : ℝ} {s t : A} {B : Finset ℕ}

private theorem jump (p : G.Route n a s t) (j k : ℕ) (hk : j + k ≤ n + 1) :
    G.d (p.val j) (p.val (j + k)) ≤ (k : ℝ) * a ∨ k = 0 := by
  by_cases hk' : k = 0
  · exact Or.inr hk'
  left
  induction k with
  | zero => exact False.elim (hk' rfl)
  | succ k ih =>
    by_cases hk₀ : k = 0
    · subst k
      simpa using p.property.2.2 j (by omega)
    have h := G.tri (p.val j) (p.val (j + k)) (p.val (j + k + 1))
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [h, ih (by omega) hk₀, p.property.2.2 (j + k) (by omega)]

theorem interior_sum (ha : 0 < a) (p : G.Route n a s t)
    (hc : G.InteriorReaches n m a s t B) (hm : 0 < m) (hm' : m + m ≤ n + 1)
    (htri : ∀ x y z, G.D x z ≤ G.D x y + G.D y z) (hzero : ∀ x, G.D x x = 0)
    {r R : ℝ} (hr : 0 ≤ r) (hs : ∀ x y, G.d x y ≤ a → G.D x y ≤ r)
    (hl : ∀ x y, G.d x y ≤ (m : ℝ) * a → G.D x y ≤ R) :
    G.D s t ≤ ((n : ℝ) + 1) * a + ((B.card : ℝ) + 1) * 3 * r + 2 * R := by
  classical
  obtain ⟨x, hx⟩ := G.interior_optimal ha p hc
  let v (j : ℕ) := x.val (min (max j m) (n + 1 - m))
  have hv (j : ℕ) (hj : m ≤ j) (hj' : j ≤ n + 1 - m) : v j = x.val j := by
    unfold v
    rw [max_eq_left hj, min_eq_left hj']
  have hl₀ : G.D s (v 0) ≤ R := by
    have h := (G.jump x 0 m (by omega)).resolve_right hm.ne'
    rw [x.property.1, zero_add] at h
    unfold v
    rw [show min (max 0 m) (n + 1 - m) = m by omega]
    exact hl _ _ h
  have hl₁ : G.D (v (n + 1)) t ≤ R := by
    have h := (G.jump x (n + 1 - m) m (by omega)).resolve_right hm.ne'
    rw [Nat.sub_add_cancel (show m ≤ n + 1 by omega), x.property.2.1] at h
    unfold v
    rw [show min (max (n + 1) m) (n + 1 - m) = n + 1 - m by omega]
    exact hl _ _ h
  let F := restrict n m G.broken x
  let f (j : ℕ) := a + if j ∈ F then r else 0
  have hstep (j : ℕ) (hj : j ≤ n) : G.D (v j) (v (j + 1)) ≤ f j := by
    unfold f
    by_cases h : m ≤ j ∧ j + m ≤ n
    · rw [hv _ h.1 (by omega), hv _ (by omega) (by omega)]
      split
      · exact (hs _ _ (x.property.2.2 j hj)).trans (le_add_of_nonneg_left ha.le)
      · next h' =>
        rw [add_zero]
        exact le_of_not_gt fun hgt => h' (mem_filter.mpr ⟨(G.broken_iff x j).mpr ⟨hj, hgt⟩, h⟩)
    · have he : v j = v (j + 1) := congrArg x.val (by omega)
      rw [he, hzero]
      split <;> positivity
  have hsum (j : ℕ) (hj : j ≤ n + 1) : G.D (v 0) (v j) ≤ ∑ i ∈ range j, f i := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      rw [sum_range_succ]
      exact (htri _ (v j) _).trans (add_le_add (ih (by omega)) (hstep j (by omega)))
  have hsum' := hsum (n + 1) le_rfl
  have he : (range (n + 1)).filter (fun i => i ∈ F) = F := by
    ext i
    rw [mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_range.mpr (Nat.lt_succ_of_le ((G.broken_iff x i).mp
      (mem_filter.mp h).1).1)
  unfold f at hsum'
  rw [sum_add_distrib, ← sum_filter, he] at hsum'
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum'
  have hcard : (F.card : ℝ) ≤ ((B.card : ℝ) + 1) * 3 := by exact_mod_cast hx
  linarith only [htri s (v 0) t, htri (v 0) (v (n + 1)) t,
    mul_le_mul_of_nonneg_right hcard hr, hl₀, hl₁, hsum']

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry
