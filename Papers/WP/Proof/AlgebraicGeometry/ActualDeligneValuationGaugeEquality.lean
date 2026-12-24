import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChangeStable
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationFrameGauge

/-! An integral model reads as the canonical coefficient on the direct pullback. -/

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

variable (h : HasFiniteGeometricAutomorphisms (Relative.retained
      (cartesianStableFamily (cartesianStableFamily G q) t) k))
    (e : cartesianStableFamily (cartesianStableFamily F p) t ≅
      kept (cartesianStableFamily (cartesianStableFamily G q) t) k h)
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)
    (c : Chart (cartesianStableFamily G q) k)
    (a : IntegralTriple (cartesianStableFamily F p) (cartesianStableFamily G q) t
      k h e c (x.read p))

local notation "E" => kept W k h
local notation "hr₁" => Nat.lt_succ_of_lt hr
local notation "τ" => Spec.preimage t

variable (h₀ : HasFiniteGeometricAutomorphisms (Relative.retained
      (cartesianStableFamily G (t ≫ q)) k))
    (e₀ : cartesianStableFamily F (t ≫ p) ≅ kept (cartesianStableFamily G (t ≫ q)) k h₀)
    {b₀ : Chart (cartesianStableFamily G (t ≫ q)) k}
    {y₀ : Triple (kept (cartesianStableFamily G (t ≫ q)) k h₀)}
    (z₀ : b₀.Upgrade h₀ y₀)

include hr in
theorem integralGauge_eq [IsLocalRing V] [Algebra ℂ V] [IsLocalRing K] [Algebra ℂ K]
    (he : e₀ ≪≫ oldIso k h₀ h (direct G q t) = direct F p t ≪≫ e) :
    Units.map (τ).hom.toMonoidHom
        (integralGauge F G p q t k h e x v (pulledFrame G q k r) c a) =
      gauge k h₀ (pulledFrame G (t ≫ q) k r) e₀ (v.read (t ≫ q)) (x.read (t ≫ p)) z₀ := by
  obtain ⟨b,hb⟩ := c.after t
  obtain ⟨u,hu⟩ := c.after_parameter t b hb
  let y := across y₀ (oldIso k h₀ h (direct G q t))
  obtain ⟨z⟩ := b.upgrade_exists h y hr
  have hs := integralGauge_at F G p q t k h e hr x v (pulledFrame G q k r) c a b hb u hu z
  have ht := gauge_through k h₀ h (direct G q t) (pulledFrame G (t ≫ q) k r)
    (pulledFrame G₀ t k (pulledFrame G q k r)) e₀ (v.read (t ≫ q)) (x.read (t ≫ p)) z₀ hr z
  rw [he,markValue_direct,mul_one] at ht
  exact mul_left_cancel (mul_right_cancel (hs.trans ht.symm))

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
