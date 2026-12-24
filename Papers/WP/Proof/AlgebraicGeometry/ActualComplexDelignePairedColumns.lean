import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneStablePair

/-! The two normalized pairs have the same lengths and the same prescribed support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Evaluation

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n a b k l : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    {X : Triple F} {p : Data X k l} {q : Data X a b}

theorem paired_columns {D : Cut F 3 a} {E : Cut F 2 b}
    (hd : Good D) (he : Good E) (ha : Apart D E)
    (hc : Geometric D) (hq : Geometric E) (h : p.Allowed D E) :
    ∃ q : Data X k l, SimplePair q ∧ q.cubic.eqn = D.eqn ∧ q.quad.eqn = E.eqn ∧
      locus q = support D ∪ support E ∧ p.Allowed q.cubic q.quad := by
  obtain ⟨q,h₁,h₂⟩ := Normalized.columns X hd he
  obtain ⟨rfl,rfl⟩ := Split.counts p q (Iso.refl _)
  subst D E
  exact ⟨q,⟨hd,he,ha,hc,hq⟩,rfl,rfl,rfl,h⟩

theorem GeometricSolution.pair {w : ℂ} {A : Resolved X k l w} (h : GeometricSolution F A) :
    ∃ q : Data X k l, SimplePair q ∧ q.cubic.eqn = A.H.eqn ∧ q.quad.eqn = A.I.eqn ∧
      locus q = support A.H ∪ support A.I ∧ A.norm.data.Allowed q.cubic q.quad :=
  paired_columns A.hH A.hI A.apart h.2.2.1 h.2.2.2 A.norm.allowed

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Evaluation
