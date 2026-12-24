import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexFppfStackFromAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCartesianDescentRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicTripleCocycle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj

/-! Effective fppf descent for stable marked families on the complex slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
-- Match the normalized section comparisons to the reconstructed family and original marks.
/-- The invariant graded algebra recovers the given descent datum on every affine fppf cover. -/
theorem actualStableComplexAffineRecovery (hRange : 2 < 2 * g + n) :
    ActualStableComplexAffineRecovery g n := by
  intro R S _ _ _ _ _ _ D
  let : Algebra ℂ S := ((algebraMap R S).comp (algebraMap ℂ R)).toAlgebra
  let u := Spec.algebraMap R S
  let F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n := D.obj ()
  let a := actualStablePseudofunctorCechArrow u D
  let i := Spec.map (CommRingCat.ofHom ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)))
  let B := C (cartesianStableFamily F (affineOverlapLeft R S))
  let E := C (cartesianStableFamily F (affineOverlapRight R S))
  have h := actualStablePseudofunctorCechArrow_cocycle u D
  have ht := pair_normalizedCocycle F a h
  have hA := actualStableComplexLogarithmicProj_affinePositiveCover F (C F) hRange
  obtain ⟨H, b, hb⟩ := exists_actualStableLogarithmicFramedPair_recovery
    F (C F) a B E i hA ht
  exact ⟨H, ⟨actualStableCartesianDescentRecovery u D H b hb⟩⟩

/-- The original stable marked families form a stack for the big fppf topology
over the complex point in the stable range. -/
theorem actualStableComplexMarkedFamily_isStack (g n : ℕ) (hRange : 2 < 2 * g + n) :
    (actualStableComplexMarkedFamilyPseudofunctor g n).IsStack
      (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))) :=
  actualStableComplexMarkedFamily_isStack_of_affineRecovery g n
    (actualStableComplexAffineRecovery hRange)

end WP.AlgebraicGeometry.MarkedCurves
