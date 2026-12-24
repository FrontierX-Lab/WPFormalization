import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! Scalar restriction of actual logarithmic powers. -/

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

section Direct

variable {S K T : Type} [CommRing S] [CommRing K] [CommRing T]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of K))
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S)) (h : w ≫ p = q)

local notation "bridge" => cartesianStableFamilyDirectToIterated F p w q h

/-- The restriction of logarithmic sections after returning to the direct pullback. -/
def restriction :
    ringOf (cartesianStableFamily F p) →+* ringOf (cartesianStableFamily F q) :=
  (marked bridge).symm.toRingEquiv.toRingHom.comp (pull (cartesianStableFamily F p) w)

private theorem inverseTransport {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra T B] [Algebra T C] (e : B ≃ₐ[T] C) (f : A →+* C) (x : A) :
    e.toRingEquiv.toRingHom ((e.symm.toRingEquiv.toRingHom.comp f) x) = f x :=
  e.apply_symm_apply (f x)

private theorem transportOnFamily {H J : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (e : H ≅ J) {A : Type} [CommRing A] (f : A →+* ringOf J) (x : A) :
    forward e (((marked e).symm.toRingEquiv.toRingHom.comp f) x) = f x := by
  rw [← marked_map]
  exact inverseTransport (marked e) f x

/-- The marked associator returns the direct restriction to the iterated section pullback. -/
theorem restriction_forward
    (x : ringOf (cartesianStableFamily F p)) :
    forward bridge (restriction F p w q h x) =
      pull (cartesianStableFamily F p) w x := by
  unfold restriction
  exact transportOnFamily bridge (pull (cartesianStableFamily F p) w) x

end Direct

end Restrictions

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
