import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Ring.Regular

/-! Equal regular principal equations differ by a genuine unit,
including on an affine branch whose ring need not be a domain. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Equality of actual principal ideals identifies a generator
with the original regular generator times a genuine unit. -/
theorem exists_actualUnit_of_equalRegularPrincipalIdeals {R : Type} [CommRing R]
    {a b : R} (hb : IsRegular b) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u : Rˣ, a = (u : R) * b := by
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
    (h ▸ Ideal.subset_span (Set.mem_singleton a))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    (h.symm ▸ Ideal.subset_span (Set.mem_singleton b))
  have hvw : v * w = 1 := by
    apply hb.left
    have hh : b = (b * v) * w := hw.trans (congrArg (· * w) hv)
    change b * (v * w) = b * 1
    rw [← mul_assoc, mul_one, ← hh]
  exact ⟨⟨v, w, hvw, (mul_comm _ _).trans hvw⟩, hv.trans (mul_comm _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves
