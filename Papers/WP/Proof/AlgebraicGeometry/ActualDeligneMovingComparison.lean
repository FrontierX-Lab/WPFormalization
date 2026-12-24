import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSymbolTransport

/-! Determinant transitions under arbitrary marked isomorphisms between distinct
moving symbols, with no transport constraint on the chosen equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {x : Triple F} {y : Triple G}

/-- A common auxiliary quotient on the target, disjoint from its chosen
equations as well as both transported source equations. -/
structure Comparison (p : Data x k l) (q : Data y k l) (a : F ≅ G) where
  u : ℕ
  v : ℕ
  D : Cut G 3 u
  E : Cut G 2 v
  goodD : Good D
  goodE : Good E
  cubic : Good p.cubic
  quad : Good p.quad
  src : (p.move a y cubic quad).Allowed D E
  tgt : q.Allowed D E

namespace Comparison

variable {p : Data x k l} {q : Data y k l} {a : F ≅ G} (h : Comparison p q a)

/-- The moving part, expressed solely as products and quotients of evaluations. -/
def ratio : Rˣ := h.src.weight / h.tgt.weight

theorem value : x.transition y a = q.adjust / p.adjust * h.ratio := by
  have he := Data.adjust_change h.src h.tgt h.goodD h.goodE
  rw [ratio, ← he, p.moved a y h.cubic h.quad, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- The auxiliary equations cancel even if their zero loci have different
cardinalities and no incidence relation to the first choice. -/
theorem independent (j : Comparison p q a) : h.ratio = j.ratio := by
  exact mul_left_cancel (h.value.symm.trans j.value)

end Comparison

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
