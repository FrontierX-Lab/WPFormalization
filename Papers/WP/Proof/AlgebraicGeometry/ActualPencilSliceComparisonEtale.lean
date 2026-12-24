import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceRestriction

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

variable {Z : Scheme.{0}} (k : Z ⟶ S) [Mono k] {e : S ⟶ U}
    (hc : C.Universal) (hp : P.Universal) (he : (identitySpan p F).Factors P e)
    (ha : Adjustment P.left P.right e k) (h : Condition C.left q)

include hc hp he ha h in
theorem restricted_test :
    LocalArtinEtale.Condition (pullback.fst C.right k ≫ C.left) q := by
  intro B _ _ _ σ ρ hρ x hx hm hh s hs z hz
  let I := Ideal.span ({x} : Set B)
  let i := sp (Ideal.Quotient.mk I)
  have hI : I ^ 2 = ⊥ := by
    rw [show I = _ from rfl, Ideal.span_singleton_pow, pow_two, hh x hm,
      Ideal.span_singleton_eq_bot]
  let l := pullback.fst C.right k
  let m := pullback.snd C.right k
  obtain ⟨u, hu, hi⟩ := h σ ρ hρ x hx hm hh s hs (z ≫ l) ((Category.assoc _ _ _).trans hz)
  have hzk : (z ≫ m) ≫ k = i ≫ u ≫ C.right := by
    rw [← Category.assoc i, show i ≫ u = z ≫ l from hi, Category.assoc, Category.assoc]
    exact congrArg (z ≫ ·) pullback.condition.symm
  obtain ⟨v, ⟨hv, hv', t, ht⟩, hvu⟩ := adjusted C P hc hp he ha I hI u (z ≫ m) hzk
  let w := pullback.lift v t ht.symm
  have hw : w ≫ l = v := pullback.lift_fst _ _ _
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (by rw [pullback.lift_fst, hv, hu])
  · apply (cancel_mono l).mp
    rw [Category.assoc, hw, hv', hi]
  rintro w' ⟨hw', hr⟩
  apply (cancel_mono l).mp
  rw [hw]
  refine hvu (w' ≫ l) ⟨(Category.assoc _ _ _).trans (hw'.trans hu.symm), ?_, w' ≫ m, ?_⟩
  · rw [← Category.assoc, hr, hi]
  rw [Category.assoc, Category.assoc]
  exact congrArg (w' ≫ ·) pullback.condition.symm

include hc hp he ha h in
/-- The normalized chart is étale on every locally finite type complex
test. The comparison before normalization only had existence of lifts. -/
theorem restricted_etale [LocallyOfFiniteType k] [LocallyOfFiniteType q]
    [LocallyOfFiniteType C.left]
    (D : MarkedChartSpan q (k ≫ p) G (cartesianStableFamily F k) V) (hd : D.Universal) :
    Etale D.left := by
  obtain ⟨i, hi⟩ := restricted_iso C k hc D hd
  let l := pullback.fst C.right k ≫ C.left
  let : Etale l := LocalArtinEtale.etale l q (restricted_test C P k hc hp he ha h)
  rw [← hi]
  exact inferInstanceAs (Etale (i.hom ≫ l))

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
