import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointSupport

/-! A single pointwise scalar compares all frame powers after specialization. -/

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

include hw in
theorem point_comparison [IsOpenImmersion p]
    {s : Point (G).prestable.curve} {t : Point (F).prestable.curve}
    {i : Fin (A G).size} {j : Fin (A F).size}
    (ht : s ≫ pullback.fst U.prestable.projection p =
      t ≫ pullback.fst U.prestable.projection w)
    (hi : inFrame G s i) (hj : inFrame F t j) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {a b : ℕ} (v : actualStablePowerPiece G a) (D : Symbol.Cut F a b),
      specializeAt U p z hw v.val = D.eqn →
        reading F ⟨D.eqn, D.grade⟩ j t = c ^ a * reading G v i s := by
  subst w
  have hs : s = t ≫ pointMap U p z := by
    apply (cancel_mono (pullback.fst U.prestable.projection p)).mp
    rw [Category.assoc,pointMap_fst,ht]
  subst s
  refine ⟨_,(lineUnit _ (directLine U p z) hi hj).ne_zero,?_⟩
  intro a b v D hv
  change Symbol.specialize U p z v.val = _ at hv
  rw [specialize_direct] at hv
  exact reading_along _ (directLine U p z) hi hj v ⟨D.eqn,D.grade⟩ hv

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
