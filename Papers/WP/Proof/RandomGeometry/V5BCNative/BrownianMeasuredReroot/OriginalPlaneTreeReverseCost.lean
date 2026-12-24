import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseHazard

/-! A telescoping bound for all requested levels after the fixed entrance. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def smoothScan (t : Forest) (x s L b : ℤ) : Prop :=
  ∀ k : ℤ, L ≤ k → k ≤ s → scan t x s < k →
    k - b < floorLabel (limb t x s k) k

theorem hit_tail (T n : ℕ) :
    hitMass ((T : ℤ) + n + 1) + 4 / ((T : ℝ) + n + 3) = 4 / ((T : ℝ) + n + 2) := by
  rw [hit_formula (by omega)]
  push_cast
  rw [show (T : ℝ) + n + 1 + 1 = T + (n : ℝ) + 2 by ring,
    show (T : ℝ) + n + 1 + 2 = T + (n : ℝ) + 3 by ring]
  field_simp
  ring

theorem rough_cost {b D h : ℤ} (hh : 0 ≤ h) (T H : ℕ)
    (hd : h + T + H ≤ D) (F : Finset Forest)
    (hf : ∀ t ∈ F, floorLabel t 0 ≤ -D ∧
      ¬smoothScan t 0 (-(T : ℤ) - 1) (-(T : ℤ) - H) b) :
    (∑ t ∈ F, treeWeight t) + 4 / ((T : ℝ) + H + 2) * hitMass h ≤
      ((H : ℝ) * hitMass b + 4 / ((T : ℝ) + 2)) * hitMass h := by
  classical
  induction H generalizing F with
  | zero =>
    have he : F = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun t ht => (hf t ht).2 ?_
      intro k h₁ h₂
      omega
    simp [he]
  | succ n ih =>
    let s : ℤ := -(T : ℤ) - 1
    let k : ℤ := -(T : ℤ) - n - 1
    let P := deepSkip s k b
    have h₁ := skip_bound (F.filter P) s k b D (by unfold s k; omega) (by
      intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      exact ⟨(hf t ht).1, hp⟩)
    have h₂ := ih (by omega) (F.filter fun t => ¬P t) (by
      intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      refine ⟨(hf t ht).1, fun he => (hf t ht).2 ?_⟩
      intro u hu hu' hs
      by_cases h : u = k
      · subst u
        exact lt_of_not_ge fun hv => hp ⟨hs, hv⟩
      · exact he u (by unfold k at h; omega) hu' hs)
    have h₃ := mul_le_mul_of_nonneg_right (hit_ge hh (show h ≤ D by omega)) (hit_nonneg b)
    have h₄ := mul_le_mul_of_nonneg_left (hit_ge hh (show h ≤ D + k by unfold k; omega))
      (hit_nonneg (-k))
    have he : -k = (T : ℤ) + n + 1 := by unfold k; omega
    rw [he] at h₁ h₄
    have h₅ := congrArg (fun a => a * hitMass h) (hit_tail T n)
    rw [← Finset.sum_filter_add_sum_filter_not F P]
    push_cast
    rw [show (T : ℝ) + (n + 1) + 2 = (T : ℝ) + n + 3 by ring]
    linarith only [h₁, h₂, h₃, h₄, h₅]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
