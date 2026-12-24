import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePullPower

/-! The prescribed specialization factors through the iterated fibre stage. -/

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


open ComplexEtale.Forget

theorem specialize_stage_hom :
    specializeAt U p z hw =
      (forward (Tail.stage U p z w hw)).comp (pull G z) := by
  cases hw
  have he : Tail.stage U p z (z ≫ p) rfl = (cartesianStableFamilyComposition p z).app U := by
    exact Iso.trans_refl _
  exact congrArg (fun a => (forward a).comp (pull G z)) he.symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
