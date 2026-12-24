import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryDirectRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryForwardPath
import Papers.WP.Proof.AlgebraicGeometry.ActualRingHomConjugateSquare

/-! Direct original restriction commutes with the two genuine marked paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section Restrictions

variable {g n : ℕ}

section Restrict

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 1000000 in
-- Compare original direct restrictions via the given pair of marked associators.
/-- The original section comparisons are natural for any marked square of
direct restrictions whose two genuine marked paths agree after iteration. -/
theorem restriction_commutes_of_paths
    (p q : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S))
    (u v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : w ≫ p = u) (hq : w ≫ q = v)
    (a : cartesianStableFamily F p ≅ cartesianStableFamily F q)
    (b : cartesianStableFamily F u ≅ cartesianStableFamily F v)
    (h : b ≪≫ cartesianStableFamilyDirectToIterated F q w v hq =
      cartesianStableFamilyDirectToIterated F p w u hp ≪≫
        (cartesianStableFamilyFunctor w).mapIso a) :
    (restriction F q w v hq).comp (forward a) =
      (forward b).comp (restriction F p w u hp) := by
  let P := cartesianStableFamily F u
  let Q := cartesianStableFamily F v
  let I := cartesianStableFamily (cartesianStableFamily F p) w
  let J := cartesianStableFamily (cartesianStableFamily F q) w
  let l : P ≅ I := cartesianStableFamilyDirectToIterated F p w u hp
  let r : Q ≅ J := cartesianStableFamilyDirectToIterated F q w v hq
  let c : I ≅ J := (cartesianStableFamilyFunctor w).mapIso a
  let p₀ := pull (cartesianStableFamily F p) w
  let q₀ := pull (cartesianStableFamily F q) w
  have hc : q₀.comp (forward a) = (forward c).comp p₀ :=
    pull_forward (cartesianStableFamily F p) w a
  have hPath := forwardPathRingHom b r l c h
  have hMarked : (marked r).toRingEquiv.toRingHom.comp (forward b) =
      (forward c).comp (marked l).toRingEquiv.toRingHom := by
    rw [marked_map, marked_map]
    exact hPath
  change ((marked r).symm.toRingEquiv.toRingHom.comp q₀).comp (forward a) =
    (forward b).comp ((marked l).symm.toRingEquiv.toRingHom.comp p₀)
  exact actualRingHomConjugateSquare (forward a) (forward b) p₀ q₀
    (marked l).toRingEquiv (marked r).toRingEquiv (forward c) hc hMarked

end Restrict

end Restrictions

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
