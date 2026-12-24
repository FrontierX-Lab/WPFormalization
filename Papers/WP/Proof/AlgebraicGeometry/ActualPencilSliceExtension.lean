import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinChartCondition

/-! Existence of an extension of a marked comparison implies versality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G H : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

/-- Each marked comparison on the small quotient lifts over the original
family. -/
def ExistsExtension (p : S ⟶ ground) (F : StableMarkedCurveFamily S g n) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ (D : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
        (B : MarkedChartSpan (Spec.map (CommRingCat.ofHom σ)) p D F
          (Spec (CommRingCat.of (A ⧸ Ideal.span {x})))),
        B.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x}))) →
          ∃ L : MarkedChartSpan (Spec.map (CommRingCat.ofHom σ)) p D F
            (Spec (CommRingCat.of A)), L.left = 𝟙 _ ∧ B.Factors L B.left

theorem ExistsExtension.condition [LocallyOfFinitePresentation p]
    (h : ExistsExtension p F) (hr : 2 < 2 * g + n)
    (C : MarkedChartSpan q p G F W) (hc : C.Universal) :
    Condition C.left q := by
  intro A _ _ _ σ ρ hρ x hx hm hk s hs z hz
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x})))
  let Z := Spec (CommRingCat.of A)
  let D := cartesianStableFamily G s
  have hE : ∀ B : MarkedChartSpan (s ≫ q) p D F (Spec (CommRingCat.of (A ⧸ Ideal.span {x}))),
      B.left = i → ∃ L : MarkedChartSpan (s ≫ q) p D F Z,
        L.left = 𝟙 _ ∧ B.Factors L B.left := by
    rw [hs]
    exact h σ ρ hρ x hx hm hk D
  obtain ⟨P, ⟨e⟩, _⟩ := exists_actualStableChartPullback_finitePresentation (s ≫ q) p D F hr
  let E := MarkedChartSpan.represented e
  have he : E.Universal := MarkedChartSpan.represented_universal e
  obtain ⟨u, hu⟩ := C.universal_pullback_left s E hc he
  let a := hu.lift z i hz
  have ha : a ≫ E.left = i := hu.lift_snd _ _ _
  have hb : a ≫ u = z := hu.lift_fst _ _ _
  obtain ⟨L, hl, hd⟩ := hE (E.reindex a) ha
  obtain ⟨t, ht, _⟩ := he L
  have ht' := (he (E.reindex a)).unique (hd.trans ht) (E.reindex_factors a)
  change (a ≫ E.left) ≫ t = a at ht'
  rw [ha] at ht'
  refine ⟨t ≫ u, ?_, ?_⟩
  · rw [Category.assoc, hu.w, ← Category.assoc, ht.1, hl, Category.id_comp]
  rw [← Category.assoc, ht', hb]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
