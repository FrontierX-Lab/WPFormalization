import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameValues
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDirectProjection

/-! The central comparison uses the prescribed base point, without fixing a pullback witness. -/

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

def specializeAt : ringOf G →+* ringOf F := by
  cases hw
  exact Symbol.specialize U p z

theorem pointMap_fst :
    pointMap U p z ≫ pullback.fst U.prestable.projection p =
      pullback.fst U.prestable.projection (z ≫ p) := by
  rw [pointMap,Category.assoc,direct_inv_fst,Iso.hom_inv_id_assoc]

theorem compares_at [IsOpenImmersion p]
    (D : Forget.Fibre.Disk (cartesianStableFamily U w).prestable.projection)
    {x : ℂ} {t : ℂ → Point (G).prestable.curve}
    {i : Fin (A G).size} {j : Fin (A F).size}
    (hx : x ∈ closedBall (0 : ℂ) D.r)
    (ht : ∀ᶠ y in 𝓝 x, t y ≫ pullback.fst U.prestable.projection p =
      D.point y ≫ pullback.fst U.prestable.projection w)
    (hi : inFrame G (t x) i) (hj : inFrame F (D.point x) j) :
    Compares G D (specializeAt U p z hw) x t i j := by
  subst w
  refine compares_of_pullback (pointMap U p z) (directLine U p z) D (specialize_direct U p z)
    hx ?_ hi hj
  filter_upwards [ht] with y hy
  apply (cancel_mono (pullback.fst U.prestable.projection p)).mp
  rw [Category.assoc,pointMap_fst,hy]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
