import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationIntegralFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedJetTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalPowerFrame

/-! Both blocks on the generic fibre of the integral basis. -/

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
variable (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)
variable {F G t k h e} {c : Chart G k}
    (b : Chart (cartesianStableFamily G t) k)
    (hb : b.U.val ≤ pullback.fst G.prestable.projection t ⁻¹ᵁ c.U.val)
    (u : b.valuesˣ)
    (hu : (pullback.fst G.prestable.projection t).appLE _ _ hb c.t = b.t * (u : b.values))

include hu in
theorem IntegralFrame.adapted [IsLocalRing V] [Algebra ℂ V] [Nontrivial K]
    {r s : ℕ} {x : SectionBasis F d r} {y : SectionBasis E d s}
    (a : IntegralFrame F G t k h e c x) (z : b.Extension h y) :
    Jets.Adapted (Iso.refl E) (Iso.refl W) (b.image u) (b.image (c.reframe t b hb))
      ((x.specialize t hr hd).move e) y (a.frame.specialize t (Nat.lt_succ_of_lt hr) hd)
      z.frame := by
  refine b.adapted_of_values h u (c.reframe t b hb) _ _ z ?_ ?_
  · intro j
    rw [SectionBasis.specialize_val,SectionBasis.move_val,SectionBasis.specialize_val]
    exact a.old j
  · let _ := b.algebra
    let _ := c.algebra
    intro j
    rw [SectionBasis.specialize_val]
    exact c.jet_transfer t b hb u hu d j _ (a.frame.mem (Fin.natAdd r j)) (a.jet j)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
