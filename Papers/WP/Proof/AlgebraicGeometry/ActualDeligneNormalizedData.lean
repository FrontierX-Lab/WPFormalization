import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnitEvaluations
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIncomingValues

/-! For four prescribed disjoint equations, the evaluation frames of the
first pair can always be arranged so the auxiliary values are identically one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
open FibreIntegral.Relative

variable {G : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    {C : Cut G 3 k} {Q : Cut G 2 m} {H : Cut G 3 s} {I : Cut G 2 t}

structure UnitData (X : Triple G) (H : Cut G 3 s) (I : Cut G 2 t) (k m : ℕ) where
  data : Data X k m
  apart : Apart data.cubic data.quad
  allowed : data.Allowed H I
  cubic : ∀ i, evaluate data.cubic H I i = 1
  quad : ∀ i, evaluate data.quad H I i = 1

theorem UnitData.incoming_one {X : Triple G} (u : UnitData X H I k m) :
    incoming u.allowed = 1 := by
  apply Units.ext
  rw [incoming_product]
  simp only [u.cubic, u.quad, Finset.prod_const_one, div_one, Units.val_one]

theorem unit_data (X : Triple G)
    (hc : Good C) (hq : Good Q) (ha : Apart C Q)
    (ch : Apart C H) (ci : Apart C I) (qh : Apart Q H) (qi : Apart Q I) :
    ∃ u : UnitData X H I k m, u.data.cubic.eqn = C.eqn ∧ u.data.quad.eqn = Q.eqn := by
  let a := normalization ch ci
  let b := normalization qh qi
  have hC := C.good_rescale a hc
  have hQ := Q.good_rescale b hq
  obtain ⟨c₅⟩ := hC.columns X.two (m := 5) rfl (by decide) (by decide)
  obtain ⟨c₆⟩ := hC.columns X.three (m := 6) rfl (by decide) (by decide)
  obtain ⟨q₅⟩ := hQ.columns X.three (m := 5) rfl (by decide) (by decide)
  obtain ⟨q₆⟩ := hQ.columns X.four (m := 6) rfl (by decide) (by decide)
  let p : Data X k m := ⟨C.rescale a,Q.rescale b,c₅,c₆,q₅,q₆⟩
  have ht : p.Allowed H I :=
    ⟨hC,hQ,C.apart_rescale a ch,C.apart_rescale a ci,Q.apart_rescale b qh,Q.apart_rescale b qi⟩
  exact ⟨⟨p,apart_both ha a b,ht,normalization_one ch ci,normalization_one qh qi⟩,rfl,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
