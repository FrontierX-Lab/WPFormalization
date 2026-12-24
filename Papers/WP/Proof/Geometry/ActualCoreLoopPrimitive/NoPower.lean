import Mathlib.Algebra.Group.End

namespace WP.V5.Stage1.CoreLoopPrimitive

variable {G H : Type*} [Group G] [Group H]

/-- Ordinary primitivity under an actual group equivalence. -/
theorem noPower_equiv (e : G ≃* H) (g : G)
    (hg : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) :
    ∀ a : H, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ e g := by
  intro a m hm he
  apply hg (e.symm a) m hm
  apply e.injective
  simpa only [map_pow, e.apply_symm_apply] using he

/-- Reversing orientation preserves the actual no-proper-power property. -/
theorem noPower_inv (g : G) (hg : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) :
    ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g⁻¹ := by
  intro a m hm he
  apply hg a⁻¹ m hm
  rw [inv_pow, he, inv_inv]

theorem noPower_conjugate (g c : G)
    (hg : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g) :
    ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ c * g * c⁻¹ := by
  simpa only [MulAut.conj_apply] using noPower_equiv (MulAut.conj c) g hg

/-- Both original unoriented free-homotopy branches retain primitivity. -/
theorem noPower_conjugate_or_inverse (g h : G)
    (hg : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g)
    (hrel : ∃ c : G, h = c * g * c⁻¹ ∨ h = c * g⁻¹ * c⁻¹) :
    ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ h := by
  obtain ⟨c, he | he⟩ := hrel
  · rw [he]
    exact noPower_conjugate g c hg
  · rw [he]
    exact noPower_conjugate g⁻¹ c (noPower_inv g hg)

/-- Primitivity of an image implies primitivity of its original element.
The actual application uses the literal subgroup inclusion. -/
theorem noPower_of_map (f : G →* H) (g : G)
    (hg : ∀ a : H, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ f g) :
    ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ g := by
  intro a m hm he
  apply hg (f a) m hm
  rw [← map_pow, he]

end WP.V5.Stage1.CoreLoopPrimitive
