import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryPairComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryRestrictionOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionComparisonTransport

/-! The original marked pair comparison commutes with restriction to a test base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section PairSquare

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "F₁" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "F₂" => cartesianStableFamily F (affineOverlapRight R S)
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local instance : Algebra R (ringOf F) :=
  ((algebraMap S (ringOf F)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (ringOf F) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))

local notation "cmp" => ActualFramedPairComparison.map (pair F a)
local notation "b₁" => changeRing (S := Pair) F
local notation "b₂" => changeRing (S := Pair₂) F

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
-- The output rings of the two triple axes may have distinct scalar structures.
/-- The pair comparison restricts to the actual marked comparison on a common affine base. -/
theorem onPair_square
    {T X Y : Type} [CommRing T] [CommRing X] [CommRing Y]
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of Pair))
    (p q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S))
    (hp : w ≫ affineOverlapLeft R S = p) (hq : w ≫ affineOverlapRight R S = q)
    (c : X ≃+* ringOf (cartesianStableFamily F p))
    (d : Y ≃+* ringOf (cartesianStableFamily F q))
    (i : (Pair ⊗[S] ringOf F) →+* X) (j : (Pair₂ ⊗[S] ringOf F) →+* Y)
    (hi : (restriction F (affineOverlapLeft R S) w p hp).comp (b₁).toRingEquiv.toRingHom =
      c.toRingHom.comp i)
    (hj : (restriction F (affineOverlapRight R S) w q hq).comp (b₂).toRingEquiv.toRingHom =
      d.toRingHom.comp j) :
    (d.symm.toRingHom.comp
      ((forward (actualAffineStableCechRestriction F a w p q hp hq)).comp c.toRingHom)).comp i =
      j.comp (cmp).toRingEquiv.toRingHom := by
  have h₀ := restriction_overlap F a w p q hp hq
  have transport := affineSectionComparisonTransport_commutes
    (b₁).toRingEquiv (b₂).toRingEquiv c d
    (forward (actualAffineStableCechTransition F a))
    (forward (actualAffineStableCechRestriction F a w p q hp hq))
    (restriction F (affineOverlapLeft R S) w p hp)
    (restriction F (affineOverlapRight R S) w q hq) i j
  have h₁ := transport hi hj h₀
  have h₂ := congrArg (fun f => j.comp f) (onPair_comparison F a)
  exact h₁.trans h₂

end PairSquare

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
