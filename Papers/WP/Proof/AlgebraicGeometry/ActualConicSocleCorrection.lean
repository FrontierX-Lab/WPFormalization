import Papers.WP.Proof.AlgebraicGeometry.ActualConicInfinitesimalSplitting

/-! Correct the node equation and the two Laurent transition maps over the socle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "ι" => algebraMap A B

variable {e t : A} {x y : B}

local notation "δ" => ι e

theorem square_zero_map (he : e * e = 0) : (ι e) * (ι e) = 0 := by
  rw [← map_mul, he, map_zero]

private theorem split_error (hg : Generates A δ x y)
    (he : e * e = 0) (ht : e * t = 0) (z : B) (hz : x * y - ι t = δ * z) :
    ∃ (a : A) (u v : B), δ * z = δ * (ι a + x * u + y * v) := by
  have hs : δ * (x * y) = δ * ι 0 := by
    rw [sub_eq_iff_eq_add.mp hz, mul_add, ← mul_assoc, square_zero_map he, zero_mul,
      zero_add, ← map_mul, ht, map_zero, mul_zero]
  obtain ⟨p, q, hp⟩ := split_layer hg (square_zero_map he) hs z
  have h₁ := congrArg (aeval x) (X_mul_divX_add p)
  have h₂ := congrArg (aeval y) (X_mul_divX_add q)
  rw [map_add, map_mul, aeval_X, aeval_C] at h₁ h₂
  refine ⟨p.coeff 0 + q.coeff 0, aeval x p.divX, aeval y q.divX, ?_⟩
  rw [hp, map_add, ← h₁, ← h₂]
  ring

/-- Any lifted node equation can be corrected to xy = t' by changing the lifts
of x and y and the parameter only inside the given square-zero ideal. -/
theorem correct_node (hg : Generates A δ x y) (he : e * e = 0)
    (ht : e * t = 0) (h : δ ∣ x * y - ι t) :
    ∃ (r : A) (u v : B), e ∣ r - t ∧ δ ∣ u - x ∧ δ ∣ v - y ∧
      e * r = 0 ∧ u * v = ι r := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, b, c, ha⟩ := split_error hg he ht z hz
  refine ⟨t + e * a, x - δ * c, y - δ * b, ⟨a, by ring⟩, ⟨-c, by ring⟩, ⟨-b, by ring⟩,
    by rw [mul_add, ← mul_assoc, ht, he, zero_mul, zero_add], ?_⟩
  rw [map_add, map_mul]
  have h₀ : δ * δ = 0 := square_zero_map he
  linear_combination hz + ha + (c * b) * h₀

/-- Multiply a coordinate by a unit reducing to one. This preserves its marked zero. -/
def adjust (e : A) (x : B) (p : Polynomial A) : B :=
  x * (1 - ι e * aeval x p)

theorem adjust_change (p : Polynomial A) : δ ∣ adjust e x p - x :=
  ⟨-x * aeval x p, by unfold adjust; ring⟩

theorem adjust_map {D : Type} [CommRing D] [Algebra A D] (f : B →ₐ[A] D) (p : Polynomial A) :
    f (adjust e x p) = adjust e (f x) p := by
  rw [adjust, adjust, map_mul, map_sub, map_one, map_mul, AlgHom.commutes, aeval_algHom_apply]

theorem adjust_zero (p : Polynomial A) : adjust e (0 : B) p = 0 := by
  rw [adjust, zero_mul]

/-- Adjust independently on each side of the overlap so the Laurent coordinates
are exact inverses, not merely inverses on the closed subscheme. -/
theorem correct_overlap (hg : Generates A δ x y) (he : e * e = 0)
    (h : δ ∣ x * y - 1) :
    ∃ p q : Polynomial A, adjust e x p * adjust e y q = 1 := by
  obtain ⟨z, hz⟩ := h
  have h₀ : δ * δ = 0 := square_zero_map he
  have hw : δ * (x * y) = δ * ι 1 := by
    rw [sub_eq_iff_eq_add.mp hz, mul_add, ← mul_assoc, h₀, zero_mul, zero_add, map_one]
  obtain ⟨p, q, hp⟩ := split_layer hg h₀ hw z
  refine ⟨p, q, ?_⟩
  rw [map_one, mul_one] at hw
  unfold adjust
  linear_combination hz + hp - (aeval x p + aeval y q) * hw +
    (x * y * aeval x p * aeval y q) * h₀

/-- Corrections at either infinity leave the corrected central equation intact
because its parameter lies in the maximal ideal. -/
theorem adjust_product (p q : Polynomial A) (h : x * y = ι t) (ht : e * t = 0) :
    adjust e x p * adjust e y q = ι t := by
  have hw : δ * (x * y) = 0 := by rw [h, ← map_mul, ht, map_zero]
  unfold adjust
  linear_combination h + (δ * aeval x p * aeval y q - aeval x p - aeval y q) * hw

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
