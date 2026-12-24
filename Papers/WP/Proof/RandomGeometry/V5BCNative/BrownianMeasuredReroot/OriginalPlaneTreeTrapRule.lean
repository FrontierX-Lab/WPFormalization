import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrap

/-! A descending path that reaches label zero must still lie before
the last scanned corner in a successful side branch. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {E a b A N : ℕ}
variable {s t : ℕ → ℕ} {cap x : ℤ} {u : Forest}

theorem Region.reduce {k : ℤ} (h : Region c a b cap A u x) (hk : k ≤ cap) :
    Region c a b k A u x := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro i j hi hi' hj hj' he hv
    exact h.2.2.2.1 i j hi hi' hj hj' he (hv.trans hk)
  · intro i j hi hi' hj hj' he hv
    exact h.2.2.2.2 i j hi hi' hj hj' he (hv.trans hk)

theorem Slide.label (h : Slide c E N s t) {j : ℕ} (hj : j ≤ N) :
    c.label (c.corner (s j)) = c.label (c.corner (s 0)) - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := (h.2 j hj).2.1
    rw [← (h.1 j (by omega)).2.2] at he
    have := ih (by omega)
    omega

theorem trap_of_scan (h : scan u x (x - 1) < 0) : Trap x u := by
  intro V c E a b A N s t cap hcap hr ht hi hN h₀ hs he
  let z := c.label (c.corner (s 0))
  have hz : z = N := by have := ht.label (le_refl N); unfold z; omega
  change z ≤ cap + 1 at hs
  have hf (j : ℕ) (hj : j ≤ N) : t j ≤ A + front u x (x - 1) (z - j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      let k := z - (j + 1 : ℕ)
      have hk : k ≤ cap := by unfold k; omega
      have hl : scan u x (x - 1) < k := by unfold k; omega
      have hs' : k ≤ x - 1 := by omega
      let d := A + front u x (x - 1) k
      have hj₀ : t j < d := by
        by_cases hzero : j = 0
        · unfold d
          subst j
          omega
        · refine lt_of_le_of_lt (ih (by omega)) (Nat.add_lt_add_left ?_ _)
          exact front_lt hl (by unfold k; omega) (by omega)
      obtain ⟨hl', ha⟩ := (hr.reduce hk).front (by omega) hl hs'
      have hj₁ : s (j + 1) ≤ d := by
        by_contra! h₁
        have hc := (ht.2 j hj).2.2 d hj₀ h₁
        rw [← (ht.1 j (by omega)).2.2, ht.label (by omega)] at hc
        change z - j ≤ c.label (c.corner d) at hc
        change c.label (c.corner d) = k at hl'
        unfold k at hl'
        omega
      obtain ⟨hu, hu', hv, hv'⟩ := hi (j + 1) hj
      have hh : c.label (c.corner (s (j + 1))) ≤ k := (ht.label hj).le
      have hm := (ha _ _ hu hu' hv hv' (ht.1 _ hj).2.2 hh).mp (Nat.lt_succ_of_le hj₁)
      exact Nat.le_of_lt_succ hm
  exact he.not_ge ((hf N le_rfl).trans (Nat.add_le_add_left (front_le _ _ _ _) _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
