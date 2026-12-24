import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTwoBases

/-! The two low power frames suffice to lift an arbitrary fibre symbol on the target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {S : Scheme.{0}} (U : StableMarkedCurveFamily S g n)
    (p : pt R ⟶ S) (z : pt ℂ ⟶ pt R)

local notation "G" => cartesianStableFamily U p
local notation "H₀" => cartesianStableFamily U (z ≫ p)
local notation "J" => cartesianStableFamily (G) z
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase


variable {w : pt ℂ ⟶ S} (hw : z ≫ p = w)
local notation "F" => cartesianStableFamily U w
open Metric

open Deligne.Symbol

include hw in
theorem lift_pair {a b : ℕ} (B : TripleFrame U)
    (hz : Function.Surjective (Spec.preimage z).hom)
    {X : Triple F} (D : Data X a b) :
    ∃ v : PowerPair G, specializeAt U p z hw v.cubic.val = D.cubic.eqn ∧
      specializeAt U p z hw v.quad.val = D.quad.eqn := by
  subst w
  exact lift_from_two_bases («F» := G) («G» := H₀)
    (x := B.two.basis p) (y := B.two.basis (z ≫ p))
    (x' := B.three.basis p) (y' := B.three.basis (z ≫ p))
    (Spec.preimage z).hom (specialize U p z) (specialize_scalar U p z)
    (specialize_low U p z B.two) (specialize_low U p z B.three) hz D

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
