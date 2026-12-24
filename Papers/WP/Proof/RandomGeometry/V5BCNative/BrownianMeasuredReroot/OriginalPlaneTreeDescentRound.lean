import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentMove

/-! Round the grid on the first descent to integer distances. Clamping
at the two ends costs at most twice one coarse interval at either end. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

def stride (d j : ℕ) : ℝ := (d : ℝ) / (2 ^ j + 1)

def atDepth (d j i : ℕ) : ℕ := ⌊(i : ℝ) * stride d j⌋₊

theorem stride_nonneg (d j : ℕ) : 0 ≤ stride d j := by unfold stride; positivity

theorem stride_mul (d j : ℕ) : (2 ^ j + 1) * stride d j = d :=
  mul_div_cancel₀ _ (by positivity)

theorem atDepth_mono (d j : ℕ) : Monotone (atDepth d j) :=
  fun _ _ h => Nat.floor_mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (stride_nonneg _ _))

theorem atDepth_bounds (d j i : ℕ) :
    (atDepth d j i : ℝ) ≤ (i : ℝ) * stride d j ∧
      (i : ℝ) * stride d j < (atDepth d j i : ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (stride_nonneg _ _)), Nat.lt_floor_add_one _⟩

theorem atDepth_le (d j i : ℕ) (hi : i ≤ 2 ^ j + 1) : atDepth d j i ≤ d := by
  have he : (i : ℝ) ≤ 2 ^ j + 1 := by exact_mod_cast hi
  exact Nat.cast_le (α := ℝ) |>.mp ((atDepth_bounds _ _ _).1.trans
    ((mul_le_mul_of_nonneg_right he (stride_nonneg _ _)).trans_eq (stride_mul _ _)))

private theorem atDepth_step {d j i r : ℕ} (h₁ : i ≤ r) (h₂ : r ≤ i + 1) :
    ((atDepth d j r - atDepth d j i : ℕ) : ℝ) ≤ stride d j + 1 := by
  rw [Nat.cast_sub (atDepth_mono d j h₁)]
  have h₃ : (r : ℝ) ≤ i + 1 := by exact_mod_cast h₂
  linarith only [(atDepth_bounds d j r).1, (atDepth_bounds d j i).2,
    mul_le_mul_of_nonneg_right h₃ (stride_nonneg d j)]

private theorem stride_cost {d a j k : ℕ} (h : d ≤ a + 1) (hj : k ≤ j) :
    ((2 ^ (j - k) : ℕ) : ℝ) * stride d j ≤ a / 2 ^ k + 1 := by
  have he : (d : ℝ) ≤ a + 1 := by exact_mod_cast h
  have h₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  push_cast
  apply le_trans (b := ((a : ℝ) + 1) / 2 ^ k)
  · rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
    linarith only [stride_mul d j, stride_nonneg d j, he]
  rw [add_div]
  exact add_le_add_right ((div_le_one (by positivity)).mpr h₁) _

theorem clamp_bounds {d a j k : ℕ} (h : d ≤ a + 1) (hk : 1 ≤ k) (hj : k ≤ j) :
    let l : ℕ := 2 ^ (j - k)
    let t := atDepth d j ∘ clamp l (2 ^ j)
    (t 0 : ℝ) ≤ 2 * a / 2 ^ k + 2 ∧
      ((d - t (2 ^ j) : ℕ) : ℝ) ≤ 2 * a / 2 ^ k + 3 ∧
      ∀ i : ℕ, ((t (i + 1) - t i : ℕ) : ℝ) ≤ a / 2 ^ j + 2 := by
  intro l t
  have h₀ : 0 < l := by unfold l; positivity
  have hp : l + l ≤ 2 ^ j := by
    have h₂ : 2 ≤ (2 : ℕ) ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [← mul_two]
    apply (Nat.mul_le_mul_left _ h₂).trans_eq
    unfold l
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hcost := stride_cost h hj
  have hm : stride d j ≤ (l : ℝ) * stride d j :=
    le_mul_of_one_le_left (stride_nonneg _ _) (by exact_mod_cast h₀)
  constructor
  · have ht : t 0 = atDepth d j l := by simp only [t, Function.comp_apply, clamp]; congr 1; omega
    rw [ht, mul_div_assoc]
    change (l : ℝ) * stride d j ≤ _ at hcost
    linarith only [hcost, (atDepth_bounds d j l).1, stride_nonneg d j, hm]
  constructor
  · have ht : t (2 ^ j) = atDepth d j (2 ^ j - l) := by
      simp only [t, Function.comp_apply, clamp]
      congr 1
      omega
    rw [ht, Nat.cast_sub (atDepth_le _ _ _ (by omega)), mul_div_assoc]
    have he := (atDepth_bounds d j (2 ^ j - l)).2
    rw [Nat.cast_sub (by omega)] at he
    push_cast at he
    change (l : ℝ) * stride d j ≤ _ at hcost
    linarith only [stride_mul d j, hcost, hm, he]
  intro i
  have hs := stride_cost (j := j) h le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at hs
  exact (atDepth_step (d := d) (j := j) (i := clamp l (2 ^ j) i)
    (r := clamp l (2 ^ j) (i + 1)) (by unfold clamp; omega) (by unfold clamp; omega)).trans
    (by linarith only [hs])

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
