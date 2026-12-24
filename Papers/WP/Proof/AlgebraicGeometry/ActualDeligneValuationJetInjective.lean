import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMonomialTransfer

/-! Divisibility at a marked section is detected under injective scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

namespace Valuation

private theorem remove_unit {B : Type} [CommRing B] (x y : B) (u : Bˣ) :
    x ∣ y * u ↔ x ∣ y := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left h _⟩
  simpa using dvd_mul_of_dvd_left h (↑u⁻¹ : B)

theorem detect_dvd {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (t : A) (v : B) (u : Bˣ)
    (hv : IsLeftRegular v) (ht : φ t = v * u)
    (h : ∀ a, v ∣ φ a → t ∣ a) (d : ℕ) (a : A) :
    v ^ d ∣ φ a ↔ t ^ d ∣ a := by
  refine ⟨?_, fun ha => ?_⟩
  · induction d generalizing a with
    | zero => simp
    | succ d ih =>
      intro he
      have h₁ := h a ((dvd_pow_self v d.succ_ne_zero).trans he)
      obtain ⟨a,rfl⟩ := h₁
      rw [pow_succ', map_mul, ht, mul_assoc] at he
      obtain ⟨b,hb⟩ := he
      rw [mul_assoc] at hb
      have h₂ : (u : B) * φ a = v ^ d * b := hv hb
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih _ ?_)
      apply (remove_unit _ _ u).mp
      rw [mul_comm, h₂]
      exact dvd_mul_right _ _
  · have he := map_dvd φ ha
    rw [map_pow, ht, mul_pow] at he
    exact (dvd_mul_right _ _).trans he

theorem detect_monomial {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (t : A) (v : B) (u w : Bˣ)
    (hv : IsLeftRegular v) (ht : φ t = v * u)
    (h : ∀ a, v ∣ φ a → t ∣ a) (d : ℕ) (a : A) :
    v ^ d ∣ (w : B) ^ d * φ a ↔ t ^ d ∣ a := by
  obtain ⟨c,hc⟩ := w.isUnit.pow d
  rw [mul_comm, ← hc, remove_unit]
  exact detect_dvd φ t v u hv ht h d a

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
