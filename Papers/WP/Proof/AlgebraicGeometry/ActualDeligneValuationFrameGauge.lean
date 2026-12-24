import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationNormalizedFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameSpecializedTransition

/-! An integral cotangent-normalized coefficient in the specified frames of both families. -/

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
    (r : unit (pt V) ≅ markedCotangent (cartesianStableFamily G q) k)
    (c : Chart (cartesianStableFamily G q) k)
    (a : IntegralTriple (cartesianStableFamily F p) (cartesianStableFamily G q) t
      k h e c (x.read p))

local notation "E" => kept W k h
local notation "hr₁" => Nat.lt_succ_of_lt hr
local notation "τ" => Spec.preimage t

def integralGauge : Vˣ :=
  ((v.read q).transition a.triple (Iso.refl _))⁻¹ * c.normalizer r

variable (b : Chart (cartesianStableFamily (cartesianStableFamily G q) t) k)
    (hb : b.U.val ≤
      pullback.fst (cartesianStableFamily G q).prestable.projection t ⁻¹ᵁ c.U.val)
    (u : b.valuesˣ)
    (hu : (pullback.fst (cartesianStableFamily G q).prestable.projection t).appLE
      _ _ hb c.t = b.t * (u : b.values))

include hr hu in
theorem integralGauge_at [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {y : Triple E} (z : b.Upgrade h y) :
    (v.read (t ≫ q)).transition z.triple (direct G q t) *
        Units.map (τ).hom.toMonoidHom (integralGauge F G p q t k h e x v r c a) *
        (b.normalizer (pulledFrame G₀ t k r))⁻¹ =
      (x.read (t ≫ p)).transition y (direct F p t ≪≫ e) := by
  have hm := a.in_frames hr b hb u hu r z
  have hx := x.specialized_transition p t hr (x.read p)
  rw [Triple.transition_id,map_one] at hx
  have hv := v.specialized_transition q t hr₁ a.triple
  have he := (v.read (t ≫ q)).transition_comp
    (a.triple.specialize t hr₁) z.triple (direct G q t) (Iso.refl _)
  rw [Iso.trans_refl] at he
  rw [integralGauge,map_mul,map_inv,hv,he,Triple.transition_comp _ ((x.read p).specialize t hr),
    ← hx,mul_one,← hm]
  rw [← mul_assoc,mul_inv_cancel_right]

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
