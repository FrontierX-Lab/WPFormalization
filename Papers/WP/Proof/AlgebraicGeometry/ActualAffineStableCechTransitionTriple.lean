import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition

/-! The original marked family cocycle on the actual triple tensor spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

/-- On the actual triple tensor spectrum, the two adjacent marked transports
give the direct marked transport along the remaining pair projection. -/
theorem actualAffineStableCechTransport_triple
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) {V : Scheme.{0}}
    (w : V ⟶ Spec (CommRingCat.of (S ⊗[R] (S ⊗[R] S))))
    (x : V ⟶ F.prestable.curve)
    (hx : x ≫ F.prestable.projection = (w ≫ affineTriplePair₁₂ R S) ≫ affineOverlapLeft R S) :
    let y := actualAffineStableCechTransport F a (w ≫ affineTriplePair₁₂ R S) x hx
    actualAffineStableCechTransport F a (w ≫ affineTriplePair₂₃ R S) y (by
      rw [actualAffineStableCechTransport_over, Category.assoc, affineTriple_middleLeg R S,
        ← Category.assoc]) =
      actualAffineStableCechTransport F a (w ≫ affineTriplePair₁₃ R S) x (by
        rw [hx, Category.assoc, affineTriple_firstLeg R S, ← Category.assoc]) := by
  refine actualAffineStableCechTransport_triangle F a h _ _ _ ?_ ?_ ?_ x hx
  · rw [Category.assoc, Category.assoc, affineTriple_middleLeg R S]
  · rw [Category.assoc, Category.assoc, affineTriple_lastLeg R S]
  · rw [Category.assoc, Category.assoc, affineTriple_firstLeg R S]

end WP.AlgebraicGeometry.MarkedCurves
