import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleRecursion

/-! The exact first-moment potential and a quadratic barrier for the second
moment hold uniformly in the truncation depth. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

theorem mass_bounds (n : ℕ) : 0 ≤ massAt n ∧ massAt n ≤ 2 := by
  rw [massAt, trunc]
  simp only [mul_one]
  refine ⟨Finset.sum_nonneg fun t _ => (treeWeight_pos t).le, ?_⟩
  rw [← treeWeight_sum.tsum_eq]
  exact treeWeight_sum.summable.sum_le_tsum _ fun t _ => (treeWeight_pos t).le

theorem first_nonneg (H R : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ firstAt H R n x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (treeWeight_pos t).le (Nat.cast_nonneg _)

theorem second_nonneg (H R : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ secondAt H R n x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (treeWeight_pos t).le (sq_nonneg _)

theorem moments_le {H R : ℤ} (hr : 0 < R) (hR : R < H) (n : ℕ) {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ H) :
    firstAt H R n x ≤ green H R x ∧ secondAt H R n x ≤ upper H R x := by
  have h₀ := (green_bounds hr hR hx hx').1
  have h₁ := upper_nonneg R hx hx'
  induction n generalizing x with
  | zero => simpa [firstAt, secondAt, trunc, trees] using And.intro h₀ h₁
  | succ n ih =>
    by_cases h : 0 < x ∧ x < H
    · have hi (i : Fin 3) : 0 ≤ offspring x i ∧ offspring x i ≤ H := by
        unfold offspring
        omega
      have hg (i : Fin 3) := green_bounds hr hR (hi i).1 (hi i).2
      have hj (i : Fin 3) := ih (hi i).1 (hi i).2 (hg i).1
        (upper_nonneg R (hi i).1 (hi i).2)
      have hb := ih hx hx' h₀ h₁
      have hm := mass_bounds n
      have hf := first_nonneg H R n x
      have hf' := Finset.sum_nonneg (s := Finset.univ)
        (fun i _ => first_nonneg H R n (offspring x i))
      have hf₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hj i).1
      have hf₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hj i).2
      have hf₃ : (∑ i : Fin 3, firstAt H R n (offspring x i)) ≤ 3 * cap R := by
        refine hf₁.trans ?_
        have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hg i).2
        simpa using hs
      have hc := hb.1.trans (green_bounds hr hR hx hx').2
      constructor
      · have h₃ := mul_le_mul hm.2 hf₁ hf' (by norm_num)
        have h₄ := mul_le_mul hm.2 hb.1 hf (by norm_num)
        rw [first_step H R n h]
        linarith only [h₃, h₄, green_equation H R x]
      · have h₃ := mul_le_mul hm.2 hf₂ (Finset.sum_nonneg fun _ _ => second_nonneg _ _ _ _)
          (by norm_num)
        have h₄ := mul_le_mul hm.2 hb.2 (second_nonneg _ _ _ _) (by norm_num)
        have h₅ := mul_le_mul hf₃ hc hf (hf'.trans hf₃)
        have h₆ : source R x ≤ 1 := by unfold source; split <;> norm_num
        rw [second_step H R n h]
        linarith only [h₃, h₄, h₅, h₆, upper_equation H R x]
    · simpa [firstAt, secondAt, trunc, visible_zero h] using And.intro h₀ h₁

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
