import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinChartCondition

/-! The small-extension property is necessary for the atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type} {T S : Scheme.{0}} (Y : ι → M g n)
    (q : T ⟶ U) (G : StableMarkedCurveFamily T g n)

variable {Y}

/-- A chart in an atlas lifts comparisons from each one-dimensional
small quotient of an Artin complex test. -/
theorem smallExtension_of_atlas
    (h : ∀ {B : Scheme.{0}} (b : B ⟶ U) (D : StableMarkedCurveFamily B g n), AtlasAt Y b D)
    (i : ι) : SmallExtensionChart (Y i).ground (Y i).family := by
  intro A _ _ _ σ _ _ x _ hx hk D B hb
  let I := Ideal.span ({x} : Set A)
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hI : I ^ 2 = ⊥ := by
    unfold I
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, hk x hx]
  obtain ⟨P, C, hc, he, _⟩ := h (Spec.map (CommRingCat.ofHom σ)) D
  obtain ⟨z, hz, _⟩ := hc i B
  have := he i
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := LocalArtinEtale.unique_section (C i).left I hI z (hz.1.trans hb)
  have lift : B.Factors (C i) (B.left ≫ t) := by
    rw [hb, ht']
    exact hz
  refine ⟨(C i).reindex t, ht, (C i).factors_reindex lift, ?_⟩
  intro L hl hs
  obtain ⟨b, hb', _⟩ := hc i L
  have heq : f ≫ b = z := by
    have e := (hc i B).unique (hs.trans hb') hz
    rwa [hb] at e
  have hbt : b = t := hu b ⟨hb'.1.trans hl, heq⟩
  apply (C i).factors_reindex
  rw [Category.id_comp, ← hbt]
  exact hb'

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
