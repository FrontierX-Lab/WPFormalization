import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerSymbolLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEquationChange

/-! A determinant ratio in degrees five and six computed using auxiliary equations
of degrees three and two in the common eighth power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
variable {a b j : ℕ} {C C' : Cut F a k} {D : Cut F 3 l} {E : Cut F 2 j}

/-- Multiplication is injective and the restriction sequence is exact in the
finite range of degrees used to compare symbols. -/
structure Good (C : Cut F a k) : Prop where
  regular : IsLeftRegular C.eqn
  exact : ∀ i, 2 ≤ i → i ≤ 6 → C.Exact i

theorem Good.columns (h : Good C) (x : SectionBasis F d r) (hm : a + d = m)
    (h₁ : 2 ≤ d) (h₂ : d ≤ 6) : Nonempty (Columns C x m) := by
  subst m
  exact Cut.columns h.regular (h.exact d h₁ h₂) x

def weigh (u : Apart C D) (v : Apart C E) : Rˣ := u.ratio / v.ratio

theorem shift {x : SectionBasis F d r} {y : SectionBasis F (d + 1) s}
    (p : Columns C x 5) (p' : Columns C' x 5) (q : Columns C y 6) (q' : Columns C' y 6)
    (hd : a + d = 5) (h : 2 ≤ d) (ha : d ≤ 3)
    (hc : Good C) (hc' : Good C') (hD : Good D) (hE : Good E)
    (u : Apart C D) (u' : Apart C' D) (v : Apart C E) (v' : Apart C' E) :
    q.frame.unit q'.frame (Iso.refl F) / p.frame.unit p'.frame (Iso.refl F) =
      weigh u v / weigh u' v' := by
  have h₂ : a + (3 + d) = 8 := by omega
  have h₃ : 3 + d ≤ 6 := by omega
  obtain ⟨r₅⟩ := hD.columns x (m := 3 + d) rfl h (by omega)
  obtain ⟨r₆⟩ := hE.columns y (m := 3 + d) (by omega) (by omega) (by omega)
  obtain ⟨w₅⟩ := hD.columns p'.frame (m := 8) rfl (by decide) (by decide)
  obtain ⟨w₆⟩ := hE.columns q'.frame (m := 8) rfl (by decide) (by decide)
  obtain ⟨z₅⟩ := hc.columns r₅.frame h₂ (by omega) h₃
  obtain ⟨z₅'⟩ := hc'.columns r₅.frame h₂ (by omega) h₃
  obtain ⟨z₆⟩ := hc.columns r₆.frame h₂ (by omega) h₃
  obtain ⟨z₆'⟩ := hc'.columns r₆.frame h₂ (by omega) h₃
  have e := upper_independent z₅ z₅' z₆ z₆'
  rw [change p r₅ p' rfl h₂ w₅ z₅ z₅' u u', change q r₆ q' rfl h₂ w₆ z₆ z₆' v v'] at e
  rw [weigh, weigh, div_div_div_comm, div_eq_div_iff_mul_eq_mul]
  exact e.symm.trans (mul_comm _ _)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
