import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryRestrictionSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCechTripleScalarFamilies

/-! The actual marked pair restriction supplies the paths in the original section square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section Restrictions

variable {g n : ℕ}

section Restrict

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "p₁" => affineOverlapLeft R S
local notation "p₂" => affineOverlapRight R S

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1300000 in
-- The original action and its restriction are compared after the actual second associator.
/-- Pullback on the genuine marked overlap commutes with the two direct restrictions. -/
theorem restriction_overlap
    (a : cartesianStableFamily F leftLeg ≅ cartesianStableFamily F rightLeg)
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (S ⊗[R] S)))
    (p q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S))
    (hp : w ≫ p₁ = p) (hq : w ≫ p₂ = q) :
    (restriction F p₂ w q hq).comp
        (forward (actualAffineStableCechTransition F a)) =
      (forward (actualAffineStableCechRestriction F a w p q hp hq)).comp
        (restriction F p₁ w p hp) := by
  have h := actualAffineStableCechRestriction_cartesian_comp F a w p q hp hq
  have hSquare := restriction_commutes_of_paths F p₁ p₂ w p q hp hq
  exact hSquare (actualAffineStableCechTransition F a)
    (actualAffineStableCechRestriction F a w p q hp hq) h

end Restrict

end Restrictions

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
