import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAuxiliarySymbol

/-! Comparison of arbitrary moving symbols through a single auxiliary rational section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

namespace Data

variable {u v : ℕ} {x : Triple F} {D : Cut F 3 u} {E : Cut F 2 v}
    {p q : Data x k l}

/-- The auxiliary divisors are chosen away from the two divisors of this symbol. -/
structure Allowed (p : Data x k l) (D : Cut F 3 u) (E : Cut F 2 v) : Prop where
  cubic : Good p.cubic
  quad : Good p.quad
  cc : Apart p.cubic D
  cq : Apart p.cubic E
  qc : Apart p.quad D
  qq : Apart p.quad E

def Allowed.weight (h : Allowed p D E) : Rˣ :=
  weigh h.cc h.cq / weigh h.qc h.qq

private theorem quotient {d' : ℕ}
    (a c : SectionBasis F d' r) (b e : SectionBasis F d' s) :
    a.unit b (Iso.refl F) / c.unit e (Iso.refl F) =
      a.unit c (Iso.refl F) / b.unit e (Iso.refl F) := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm, mul_comm (a.unit c _),
    ← SectionBasis.unit_comp, ← SectionBasis.unit_comp]

theorem adjust_change (h : Allowed p D E) (j : Allowed q D E) (hD : Good D) (hE : Good E) :
    p.adjust / q.adjust = h.weight / j.weight := by
  have hc := shift p.c5 q.c5 p.c6 q.c6 rfl (by decide) (by decide)
    h.cubic j.cubic hD hE h.cc j.cc h.cq j.cq
  have hb := shift p.q5 q.q5 p.q6 q.q6 rfl (by decide) (by decide)
    h.quad j.quad hD hE h.qc j.qc h.qq j.qq
  rw [adjust, adjust, div_div_div_comm, quotient p.c6.frame, quotient p.c5.frame,
    div_div_div_comm, hc, hb, div_div_div_comm]
  rfl

/-- The auxiliary expression is independent of both original equations, all lifts,
and the local frames on the two zero loci. -/
theorem canonical (h : Allowed p D E) (j : Allowed q D E) (hD : Good D) (hE : Good E) :
    p.adjust / h.weight = q.adjust / j.weight := by
  rw [div_eq_div_iff_mul_eq_mul]
  exact div_eq_div_iff_mul_eq_mul.mp (adjust_change h j hD hE) |>.trans (mul_comm _ _)

end Data

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
