import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitPowerDivisor

/-! A symbol for the actual Deligne line from the quotient of two powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

/-- The two cuts of orders three and two present the same fifth and sixth powers.
The quotient of their equations is a rational section of the original line. -/
structure Data (x : Triple F) (k l : ℕ) where
  cubic : Cut F 3 k
  quad : Cut F 2 l
  c5 : Columns cubic x.two 5
  c6 : Columns cubic x.three 6
  q5 : Columns quad x.three 5
  q6 : Columns quad x.four 6

variable {x : Triple F} {y : Triple G} {a : F ≅ G}

namespace Data

variable (p : Data x k l) (q : Data y k l)

/-- Correction from the given frames on the second determinant difference
to the frame defined by the equations and the trivializations on their zeroes. -/
def adjust : Rˣ :=
  p.c6.frame.unit p.q6.frame (Iso.refl F) / p.c5.frame.unit p.q5.frame (Iso.refl F)

private theorem square (u : SectionBasis F d r) (v : SectionBasis F d s)
    (w : SectionBasis G d k) (z : SectionBasis G d l) (a : F ≅ G) :
    w.unit z (Iso.refl G) * u.unit w a = v.unit z a * u.unit v (Iso.refl F) := by
  rw [← SectionBasis.unit_comp, ← SectionBasis.unit_comp, Iso.trans_refl, Iso.refl_trans]

private theorem diff (A B C U V W Z e f g h p q : Rˣ)
    (h₅ : U * (e * A * p ^ 5) = f * B * q ^ 5 * V)
    (h₆ : W * (g * B * p ^ 6) = h * C * q ^ 6 * Z) :
    C * A * B⁻¹ ^ 2 = (W / U) / (Z / V) * (g / e / (h / f)) * (p / q) := by
  have ht : C * A * B⁻¹ ^ 2 = (C * A) / (B * B) := by
    rw [div_eq_mul_inv, mul_inv_rev, pow_two]
  rw [ht, div_eq_mul_inv (W / U), inv_div, div_eq_mul_inv (g / e), inv_div,
    div_mul_div_comm, div_mul_div_comm g, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  refine mul_right_cancel (show _ * (p ^ 5 * q ^ 5) = _ * (p ^ 5 * q ^ 5) from ?_)
  calc
    _ = (h * C * q ^ 6 * Z) * (U * (e * A * p ^ 5)) := by rw [pow_succ q 5]; ac_rfl
    _ = (W * (g * B * p ^ 6)) * (f * B * q ^ 5 * V) := by rw [h₅, h₆]
    _ = _ := by rw [pow_succ p 5]; ac_rfl

theorem transition {c b : Rˣ} {u : Fin k → Rˣ} {v : Fin l → Rˣ}
    (h : Transport p.cubic q.cubic a c u) (j : Transport p.quad q.quad a b v) :
    x.transition y a = q.adjust / p.adjust *
      (c ^ x.dim₃ / c ^ x.dim₂ / (b ^ x.dim₄ / b ^ x.dim₃)) *
      ((∏ i, u i) / ∏ i, v i) := by
  have h₅ := square p.c5.frame p.q5.frame q.c5.frame q.q5.frame a
  have h₆ := square p.c6.frame p.q6.frame q.c6.frame q.q6.frame a
  rw [h.factor p.c5 q.c5, j.factor p.q5 q.q5] at h₅
  rw [h.factor p.c6 q.c6, j.factor p.q6 q.q6] at h₆
  exact diff _ _ _ _ _ _ _ _ _ _ _ _ _ h₅ h₆

theorem transition_fixed {u : Fin k → Rˣ} {v : Fin l → Rˣ}
    (h : Transport p.cubic q.cubic a 1 u) (j : Transport p.quad q.quad a 1 v) :
    x.transition y a = q.adjust / p.adjust * ((∏ i, u i) / ∏ i, v i) := by
  simpa using p.transition q h j

end Data

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
