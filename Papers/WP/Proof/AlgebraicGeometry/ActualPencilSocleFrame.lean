import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBasis

/-! Simultaneous lifting of the unit and all primitive vectors of an affine pencil
frame on a prescribed square-zero extension of the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A] {ι : Type}

/-- The two affine coordinate lists of a homogeneous basis and the compatibility
of the primitive generators on the overlap. -/
structure AffineFrame (q : X ⟶ Spec (CommRingCat.of A)) (C : Coordinates X)
    (d : ι → ℕ) (o : ι) where
  x : ι → Γ(X, C.U)
  y : ι → Γ(X, C.V)
  unitU : x o = 1
  unitV : y o = 1
  match_on : ∀ j, Matches C.g (d j) (x j) (y j)
  basisU : ChartBasis q C.g x
  basisV : ChartBasis q C.f y

variable {e : A} (hs : e * e = 0)
    {q : X ⟶ Spec (CommRingCat.of A)} [Flat q] [X.IsSeparated]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))

include hs h in
/-- Positive-degree primitive generators lift, retaining the unit in degree zero,
and no additional flatness or basis condition on their lifts is required. -/
theorem lift_affine_frame {C : Coordinates Z} {Q : Coordinates X}
    (hl : Lifts i C Q) (hL : Difference C.g C.V 1)
    {d : ι → ℕ} {o : ι} (hd : d o = 0) (hu : ∀ j, d j = 0 → j = o)
    (B : AffineFrame r C d o) :
    ∃ B' : AffineFrame q Q d o,
      (∀ j, i.appLE Q.U C.U hl.opensU.ge (B'.x j) = B.x j) ∧
      (∀ j, i.appLE Q.V C.V hl.opensV.ge (B'.y j) = B.y j) := by
  have H (j : ι) : ∃ (a : Γ(X, Q.U)) (b : Γ(X, Q.V)),
      i.appLE Q.U C.U hl.opensU.ge a = B.x j ∧ i.appLE Q.V C.V hl.opensV.ge b = B.y j ∧
        Matches Q.g (d j) a b ∧ (j = o → a = 1 ∧ b = 1) := by
    by_cases hj : j = o
    · subst j
      refine ⟨1, 1, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
      · rw [map_one, B.unitU]
      · rw [map_one, B.unitV]
      · rw [Matches, hd, pow_zero, one_mul, map_one, map_one]
    obtain ⟨a, b, ha, hb, hM⟩ := lift_matches hs h hl hL (d j)
      (Nat.pos_of_ne_zero (fun hz => hj (hu j hz))) (B.x j) (B.y j) (B.match_on j)
    exact ⟨a, b, ha, hb, hM, fun hj' => (hj hj').elim⟩
  choose a b ha hb hM h₀ using H
  have hn : IsNilpotent (Ideal.span ({e} : Set A)) := by
    refine ⟨2, ?_⟩
    rw [Ideal.span_singleton_pow, pow_two, hs]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hU := lift_chart_basis hn h Q.affineU hl.opensU Q.g a C.g B.x hl.coordU ha B.basisU
  have hV := lift_chart_basis hn h Q.affineV hl.opensV Q.f b C.f B.y hl.coordV hb B.basisV
  exact ⟨⟨a, b, (h₀ o rfl).1, (h₀ o rfl).2, hM, hU, hV⟩, ha, hb⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
