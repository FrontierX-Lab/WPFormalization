import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceMoves

/-! The action of the universal self-comparison on any marked comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

variable (C : MarkedChartSpan q p G F W) (P : MarkedChartSpan p p F F U)

variable {Z : Scheme.{0}} {k : Z ⟶ S} {e : S ⟶ U}
    (hc : C.Universal) (hp : P.Universal) (he : (identitySpan p F).Factors P e)
    (ha : Adjustment P.left P.right e k)

include hc hp he ha in
theorem adjusted {B : Type} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (s : Spec (CommRingCat.of B) ⟶ W) (z : Spec (CommRingCat.of (B ⧸ I)) ⟶ Z)
    (hz : z ≫ k = sp (Ideal.Quotient.mk I) ≫ s ≫ C.right) :
    ∃! v : Spec (CommRingCat.of B) ⟶ W,
      v ≫ C.left = s ≫ C.left ∧ sp (Ideal.Quotient.mk I) ≫ v = sp (Ideal.Quotient.mk I) ≫ s ∧
        ∃ t : Spec (CommRingCat.of B) ⟶ Z, t ≫ k = v ≫ C.right := by
  let i := sp (Ideal.Quotient.mk I)
  obtain ⟨u, ⟨hu, hi, t, ht⟩, huniq⟩ := ha I hI (s ≫ C.right) z hz
  obtain ⟨v, hv⟩ := moves_output (P := P) hc hu
  have h₀ : Moves C P (i ≫ s) (z ≫ k ≫ e) (i ≫ s) := by
    rw [← Category.assoc, hz, ← Category.assoc i]
    exact moves_identity C he _
  have h₁ : Moves C P (i ≫ s) (z ≫ k ≫ e) (i ≫ v) := by
    rw [← hi]
    exact hv.restrict i
  refine ⟨v, ⟨hv.left, Moves.unique_output hc h₁ h₀, t, ht.trans hv.right.symm⟩, ?_⟩
  rintro v' ⟨hl', hi', t', ht'⟩
  obtain ⟨u', hu'⟩ := moves_arrow (C := C) hp hl'
  have h₂ : Moves C P (i ≫ s) (i ≫ u') (i ≫ s) := by
    have H := hu'.restrict i
    rw [show i ≫ v' = i ≫ s from hi'] at H
    exact H
  have h₃ : u' = u := huniq u' ⟨hu'.source, Moves.unique_arrow hp h₂ h₀,
    t', ht'.trans hu'.right⟩
  subst u'
  exact Moves.unique_output hc hu' hv

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
