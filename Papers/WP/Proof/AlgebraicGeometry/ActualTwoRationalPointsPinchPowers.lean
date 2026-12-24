import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! The two-point ideal and every positive power are unchanged by passage
between the affine pinching algebra and the original algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)

private abbrev R := f.equalizer g
private abbrev I := RingHom.ker f.toRingHom ⊓ RingHom.ker g.toRingHom
private abbrev m := (I f g).comap (algebraMap (R f g) B)

private theorem lift_twoPointIdeal (b : B) (hb : b ∈ I f g) :
    ∃ a : R f g, a ∈ m f g ∧ (a : B) = b := by
  have hf : f b = 0 := hb.1
  have hg : g b = 0 := hb.2
  exact ⟨⟨b, hf.trans hg.symm⟩, hb, rfl⟩

private theorem lift_twoPointIdeal_pow (n : ℕ) :
    ∀ b ∈ (I f g) ^ (n + 1), ∃ a : R f g, a ∈ (m f g) ^ (n + 1) ∧ (a : B) = b := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using lift_twoPointIdeal f g
  | succ n hn =>
    intro b hb
    rw [pow_succ] at hb ⊢
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro b₀ hb₀ b₁ hb₁
      obtain ⟨a₀, ha₀, rfl⟩ := hn b₀ hb₀
      obtain ⟨a₁, ha₁, rfl⟩ := lift_twoPointIdeal f g b₁ hb₁
      exact ⟨a₀ * a₁, Ideal.mul_mem_mul ha₀ ha₁, rfl⟩
    · intro b₀ b₁ hb₀ hb₁
      obtain ⟨a₀, ha₀, rfl⟩ := hb₀
      obtain ⟨a₁, ha₁, rfl⟩ := hb₁
      exact ⟨a₀ + a₁, Ideal.add_mem _ ha₀ ha₁, rfl⟩

/-- The powers of the conductor ideal computed in the pinching algebra
are the exact restrictions of the original two-point ideal powers. -/
theorem twoRationalPointsPinch_pow_comap (n : ℕ) :
    ((I f g) ^ n).comap (algebraMap (R f g) B) = (m f g) ^ n := by
  cases n with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Ideal.comap_top]
  | succ n =>
    apply le_antisymm
    · intro a ha
      obtain ⟨a', ha', he⟩ := lift_twoPointIdeal_pow f g n (a : B) ha
      exact Subtype.val_injective he ▸ ha'
    · apply (Ideal.map_le_iff_le_comap).mp
      rw [Ideal.map_pow]
      exact pow_le_pow_left' ((Ideal.map_le_iff_le_comap).mpr le_rfl) _

/-- Every actual truncated pinching neighbourhood embeds in the original
truncation at the two-point ideal, through its literal quotient map. -/
theorem twoRationalPointsPinch_quotient_map_injective (n : ℕ) :
    Function.Injective (Ideal.quotientMap ((I f g) ^ n) (algebraMap (R f g) B)
      (I := (m f g) ^ n) (twoRationalPointsPinch_pow_comap f g n).ge) :=
  Ideal.quotientMap_injective' (H := (twoRationalPointsPinch_pow_comap f g n).ge)
    (twoRationalPointsPinch_pow_comap f g n).le

end WP.AlgebraicGeometry
