import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingDown

/-! Compare with the quartic test function on the designated band and
propagate the resulting lower bound back to the entrance level. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

variable {y : ℤ} {P : Forest → Prop} {W : ℤ → Forest → Prop} {b : ℝ}

theorem midpoint (right : Bool) (hy : 1024 ≤ y) (hb : 0 ≤ b)
    (hw : reserveRate W y b) (hp : ∀ t, P t → hit y t) :
    b * (crossing * amount P) * Width.chance ≤ reserved right y W P (3000000 * y) := by
  let a := b * (crossing * amount P)
  have ha : 0 ≤ a := mul_nonneg hb (mul_nonneg crossing_pos.le (amount_nonneg P))
  let f := fun t => a * (Width.chance * profile y t)
  let g := fun t => reserved right y W P (t + 2999996 * y)
  have h₁ : f (3 * y) ≤ g (3 * y) := by
    unfold f
    rw [profile_left, mul_zero, mul_zero]
    exact amount_nonneg _
  have h₂ : f (5 * y) ≤ g (5 * y) := by
    unfold f
    rw [profile_right, mul_zero, mul_zero]
    exact amount_nonneg _
  have hs (x) (hx : 3 * y < x) (hx' : x < 5 * y) :
      f x - g x ≤ transfer y f x - transfer y g x := by
    have hh := exposure right hy hb hw hp hx hx'
    have he := mul_le_mul_of_nonneg_left (profile_sub hy x) ha
    rw [mul_add] at he
    change transfer y (reserved right y W P) (x + 2999996 * y) + a * _ ≤ g x at hh
    unfold f
    rw [transfer_mul, show transfer y g x =
      transfer y (reserved right y W P) (x + 2999996 * y) from transfer_translate _ _ _ _]
    linarith only [hh, he]
  have he := transfer_compare hy f g h₁ h₂ hs (x := 4 * y) (by omega) (by omega)
  unfold f g at he
  rw [profile_mid hy, mul_one, show 4 * y + 2999996 * y = 3000000 * y by ring] at he
  exact he

def gain (b : ℝ) := crossing * (b * crossing * Width.chance)

theorem gain_pos (hb : 0 < b) : 0 < gain b :=
  mul_pos crossing_pos (mul_pos (mul_pos hb crossing_pos) Width.chance_pos)

theorem reserved_lower (right : Bool) (hy : 1024 ≤ y) (hb : 0 ≤ b)
    (hw : reserveRate W y b) (hp : ∀ t, P t → hit y t) :
    gain b * amount P ≤ reserved right y W P (32 * y) := by
  have ht := midpoint right hy hb hw hp
  have hn := mul_nonneg (mul_nonneg hb (mul_nonneg crossing_pos.le (amount_nonneg P)))
    Width.chance_pos.le
  have he := crossing_bound (x := 32 * y) (l := y) (r := 3000000 * y) hy (by omega)
    (reserved right y W P) (amount_nonneg _) hn ht
    (fun t hl hr => reserved_step _ _ hy ⟨hl, by omega⟩ hp) (by omega) (by omega)
  exact le_trans (le_of_eq (by unfold gain; ring)) he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
