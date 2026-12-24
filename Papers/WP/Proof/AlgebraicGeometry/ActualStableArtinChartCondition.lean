import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartExtensionPoint

/-! Formulate the infinitesimal atlas condition entirely on stable
marked families over local Artin bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G H : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

/-- Each marked comparison on the small quotient lifts over the original
family, uniquely up to a map of spans over both targets. -/
def SmallExtensionChart (p : S ⟶ ground) (F : StableMarkedCurveFamily S g n) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ (D : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
        (B : MarkedChartSpan (Spec.map (CommRingCat.ofHom σ)) p D F
          (Spec (CommRingCat.of (A ⧸ Ideal.span {x})))),
        B.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x}))) → B.Extends

theorem SmallExtensionChart.condition [LocallyOfFinitePresentation p]
    (h : SmallExtensionChart p F) (hr : 2 < 2 * g + n)
    (C : MarkedChartSpan q p G F W) (hc : C.Universal) :
    LocalArtinEtale.Condition C.left q := by
  intro A _ _ _ σ ρ hρ x hx hm hk s hs z hz
  apply C.lift_point hc hr s _ _ z hz
  rw [hs]
  exact h σ ρ hρ x hx hm hk (cartesianStableFamily G s)

end WP.AlgebraicGeometry.MarkedCurves
