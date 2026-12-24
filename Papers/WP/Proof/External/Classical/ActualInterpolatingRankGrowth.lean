import Papers.WP.Proof.External.Classical.ActualSectionGrowthTest

/-! A dimension estimate for the actual image of restriction to a curve. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {A B D E Z : ModuleCat.{0} K}

/-- The old restriction image injects into the kernel on the new image.
Surjectivity is only needed on the finite point scheme. -/
theorem restriction_rank_growth (r : A →ₗ[K] B) (s : D →ₗ[K] E)
    (f : A →ₗ[K] D) (g : B →ₗ[K] E) (p : E →ₗ[K] Z)
    (comm : ∀ x, g (r x) = s (f x)) (hi : Function.Injective g)
    (hz : ∀ x, p (g x) = 0) (hp : Function.Surjective (p.comp s))
    (hs : Module.Finite K s.range) :
    Module.finrank K r.range + Module.finrank K Z ≤ Module.finrank K s.range := by
  let e := p.domRestrict s.range
  have he : Function.Surjective e := by
    intro z
    obtain ⟨x, hx⟩ := hp z
    exact ⟨⟨s x, x, rfl⟩, hx⟩
  let b := (g.domRestrict r.range).codRestrict s.range (by
    rintro ⟨_, x, rfl⟩
    exact ⟨f x, (comm x).symm⟩)
  let a := b.codRestrict e.ker (fun x => hz x.val)
  have hai : Function.Injective a := by
    intro x y h
    exact Subtype.ext (hi (congrArg (fun z : e.ker => z.val.val) h))
  have hr := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he, finrank_top] at hr
  rw [add_comm, ← hr]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hai) _

/-- A finite initial delay in interpolation contributes only a linear
error term in the surface section count. -/
theorem delayed_restriction_growth (a b : ℕ → ℕ) (c N : ℕ)
    (ha : ∀ j, a (j + 1) = a j + b (j + 1))
    (hb : ∀ j, N ≤ j → b j + c ≤ b (j + 1)) (n : ℕ) :
    2 * (n : ℝ) * (-(N : ℝ) * c) + (c : ℝ) * n * (n + 1 : ℝ) ≤ 2 * (a n : ℝ) := by
  have h (j : ℕ) : (c : ℝ) * j ≤ b j + (N : ℝ) * c := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero]; positivity
    | succ j ih =>
      rw [Nat.cast_add, Nat.cast_one]
      by_cases hj : N ≤ j
      · have he : (b j : ℝ) + c ≤ b (j + 1) := by exact_mod_cast hb j hj
        linarith only [ih, he]
      · have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.lt_of_not_ge hj : j + 1 ≤ N)
        exact (mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg c)).trans
          (by rw [mul_comm]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
  | succ n ih =>
    have ht := h (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at ht
    rw [ha, Nat.cast_add, Nat.cast_one, Nat.cast_add]
    linarith only [ih, ht]

end WP.NefFoundations.NativeCuts
