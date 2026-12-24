import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoScan

/-! Sum over the first skipped subtree too deep for a fixed target height. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

theorem flat_cost {D h : ℤ} (hh : 0 ≤ h) (T b H : ℕ)
    (hd : h + T + H ≤ D) (F : Finset Forest)
    (hf : ∀ t ∈ F, floorLabel t 0 ≤ -D ∧
      ¬Flat t 0 (-(T : ℤ) - 1) (-(T : ℤ) - H) (b + 1)) :
    (∑ t ∈ F, treeWeight t) + 4 / ((T : ℝ) + H + 2) * hitMass h ≤
      (4 / ((b : ℝ) + 2) + 4 / ((T : ℝ) + 2)) * hitMass h := by
  classical
  induction H generalizing b F with
  | zero =>
    have he : F = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun t ht => (hf t ht).2 ?_
      intro k h₁ h₂
      omega
    have hu := mul_nonneg (show 0 ≤ 4 / ((b : ℝ) + 2) by positivity) (hit_nonneg h)
    rw [he, Finset.sum_empty, zero_add, Nat.cast_zero, add_zero, add_mul]
    exact le_add_of_nonneg_left hu
  | succ n ih =>
    let s : ℤ := -(T : ℤ) - 1
    let k : ℤ := -(T : ℤ) - n - 1
    let P := deepSkip s k (b + 1)
    have h₁ := skip_bound (F.filter P) s k (b + 1) D (by unfold s k; omega) (by
      intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      exact ⟨(hf t ht).1, hp⟩)
    have h₂ := ih (b + 1) (by omega) (F.filter fun t => ¬P t) (by
      intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      refine ⟨(hf t ht).1, fun he => (hf t ht).2 ?_⟩
      intro u hu hu' hs
      by_cases h : u = k
      · subst u
        by_contra! hv
        exact hp ⟨hs, by unfold k s at *; omega⟩
      have hl := he u (by unfold k at h; omega) hu' hs
      omega)
    have h₃ := mul_le_mul_of_nonneg_right (hit_ge hh (show h ≤ D by omega)) (hit_nonneg (b + 1))
    have h₄ := mul_le_mul_of_nonneg_left (hit_ge hh (show h ≤ D + k by unfold k; omega))
      (hit_nonneg (-k))
    have he : -k = (T : ℤ) + n + 1 := by unfold k; omega
    rw [he] at h₁ h₄
    have h₅ := congrArg (fun a => a * hitMass h) (hit_tail T n)
    have h₆ := congrArg (fun a => a * hitMass h) (hit_tail b 0)
    simp only [Nat.cast_zero, add_zero] at h₆
    rw [← Finset.sum_filter_add_sum_filter_not F P]
    push_cast at h₂ ⊢
    rw [show (T : ℝ) + (n + 1) + 2 = (T : ℝ) + n + 3 by ring]
    rw [show (b : ℝ) + 1 + 2 = (b : ℝ) + 3 by ring] at h₂
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
