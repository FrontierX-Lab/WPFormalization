import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationTransportAdapted
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetLogarithmicComparison

/-! The change in the logarithmic determinant for the generic comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained



open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V]
    {K : Type} [CommRing K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

variable (t : pt K ⟶ pt V)
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)


variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G t) k))
    (e : cartesianStableFamily F t ≅
      kept (cartesianStableFamily G t) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n)
variable (c : Chart G k) (x : Triple F)

structure IntegralTriple where
  two : IntegralFrame F G t k h e c x.two
  three : IntegralFrame F G t k h e c x.three
  four : IntegralFrame F G t k h e c x.four

namespace IntegralTriple
variable {F G t k h e c x} (a : IntegralTriple F G t k h e c x)

def triple : Triple G where
  dim₂ := x.dim₂ + 2
  dim₃ := x.dim₃ + 3
  dim₄ := x.dim₄ + 4
  two := a.two.frame
  three := a.three.frame
  four := a.four.frame

variable (b : Chart (cartesianStableFamily G t) k)
    (hb : b.U.val ≤ pullback.fst G.prestable.projection t ⁻¹ᵁ c.U.val)
    (u : b.valuesˣ)
    (hu : (pullback.fst G.prestable.projection t).appLE _ _ hb c.t = b.t * (u : b.values))

include hu in
theorem transition [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {y : Triple E} (z : b.Upgrade h y) :
    (a.triple.specialize t (Nat.lt_succ_of_lt hr)).transition z.triple (Iso.refl W) =
      (x.specialize t hr).transition y e * (b.image (c.reframe t b hb) ^ 2 * b.image u) := by
  refine Eq.trans ?_ (congrArg (· * _) (across_transition (x.specialize t hr) e y))
  have h₂ := a.two.adapted hr le_rfl b hb u hu z.two
  have h₃ := a.three.adapted hr (by decide) b hb u hu z.three
  have h₄ := a.four.adapted hr (by decide) b hb u hu z.four
  refine Jets.transition (x := across (x.specialize t hr) e) (y := y)
    (z := a.triple.specialize t (Nat.lt_succ_of_lt hr)) (v := z.triple)
    (Iso.refl E) (Iso.refl W) (b.image u) (b.image (c.reframe t b hb))
    ?_ ?_ ?_
  all_goals
    simp only [across, Triple.specialize, TripleFrame.read, Triple.frame, Chart.Upgrade.triple,
      triple]
  · exact h₂
  · exact h₃
  · exact h₄

end IntegralTriple
end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
