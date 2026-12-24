import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFloor

/-! Count low vertices whose entire ancestral path stays in the strip (0,H).
Each leaf of the binary encoding corresponds to one actual plane vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def visible (H R : ℤ) : Forest → ℤ → ℕ
  | .nil, x => if 0 < x ∧ x < H ∧ x ≤ R then 1 else 0
  | .node i l r, x => if 0 < x ∧ x < H then
      visible H R l (offspring x i) + visible H R r x else 0

theorem visible_zero {H R x : ℤ} (hx : ¬(0 < x ∧ x < H)) (t : Forest) :
    visible H R t x = 0 := by
  cases t with
  | nil => rw [visible, ite_eq_right (fun h => hx ⟨h.1, h.2.1⟩)]
  | node i l r => rw [visible, ite_eq_right hx]

theorem visible_le_low (H R : ℤ) (t : Forest) (x : ℤ) :
    visible H R t x ≤ low t x R := by
  induction t generalizing x with
  | nil => simp only [visible, low]; split_ifs <;> omega
  | node i l r hl hr =>
    rw [visible, low]
    split
    · exact Nat.add_le_add (hl _) (hr _)
    · exact Nat.zero_le _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
