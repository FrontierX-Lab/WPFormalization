import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedBaseModel
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationGaugeEquality

/-! Extending the base preserves the comparison read in the original family frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.SectionConormal WP.Geometry.Prestable
open ArbitraryLogarithmic

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {V K : Type} [CommRing V] [CommRing K] {g n : ℕ}
    {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt V ⟶ S) (q : pt V ⟶ T) (t : pt K ⟶ pt V) (k : Fin (n + 1))

local notation "F₀" => cartesianStableFamily F p
local notation "G₀" => cartesianStableFamily G q
local notation "U" => cartesianStableFamily F₀ t
local notation "W" => cartesianStableFamily G₀ t


variable (h : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily G q) k))
    (e : cartesianStableFamily F p ≅ kept (cartesianStableFamily G q) k h)
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)
    {c : Chart (cartesianStableFamily G q) k}
    (z : c.Upgrade h (across (x.read p) e))
local notation "h₁" => stableOver k G₀ t h
local notation "e₁" => liftedIso k G₀ h t e
local notation "τ" => Spec.preimage t

def value : Vˣ :=
  gauge k h (pulledFrame G q k r) e (v.read q) (x.read p) z

theorem value_eq :
    value F G p q k h e x v r z =
      ((v.read q).transition z.triple (Iso.refl _))⁻¹ *
        c.normalizer (pulledFrame G q k r) := by
  rw [value,gauge,← across_transition (x.read p) e,Triple.transition_id,mul_one]

include hr in
theorem value_pull [IsLocalRing V] [Algebra ℂ V] [IsLocalRing K] [Algebra ℂ K]
    (h₀ : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily G (t ≫ q)) k))
    (e₀ : cartesianStableFamily F (t ≫ p) ≅ kept (cartesianStableFamily G (t ≫ q)) k h₀)
    (he : e₀ ≪≫ oldIso k h₀ h₁ (direct G q t) = direct F p t ≪≫ e₁)
    {b : Chart (cartesianStableFamily G (t ≫ q)) k}
    {y : Triple (kept (cartesianStableFamily G (t ≫ q)) k h₀)}
    (w : b.Upgrade h₀ y) :
    Units.map (τ).hom.toMonoidHom (value F G p q k h e x v r z) =
      gauge k h₀ (pulledFrame G (t ≫ q) k r) e₀ (v.read (t ≫ q)) (x.read (t ≫ p)) w := by
  rw [value_eq]
  exact integralGauge_eq F G p q t k h₁ e₁ hr x v r c
    (modelTriple k G₀ h t e (x := x.read p) z) h₀ e₀ w he

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
