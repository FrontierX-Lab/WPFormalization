import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalizedGroundGlobalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePairLocalizationSurjectivity

/-! Joint surjectivity of the original finite mark evaluations descends
from their actual affine localizations at every maximal ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R]
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev q := F.prestable.projection
private abbrev M := actualSingleMarkDivisorLine F 2

set_option maxHeartbeats 1650000 in
-- The same original pair is lifted locally before clearing both denominators.
/-- One original finite marked pair is in the global evaluation image
if it is in the image after each original maximal localization. -/
theorem actualTrinionFiniteMarkEvaluation_pair_lifts_of_maximal_localizations
    (y : R × R)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      Prod.map (algebraMap R (Localization.AtPrime P)) (algebraMap R (Localization.AtPrime P)) y ∈
        LinearMap.range (actualTrinionFiniteMarkEvaluation (cartesianStableFamily F
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P))))))) :
    y ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation F) := by
  apply actualAffinePair_mem_range_of_localized_numerators
  intro P hP
  let R' := Localization.AtPrime P
  let u := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let B := cartesianStableFamily F u
  obtain ⟨z,hz⟩ := h P
  let : IsProper (q F) := F.prestable.proper
  let : (M F).IsLocallyFree := actualSingleMarkDivisorLine_locallyFree_over_any_base F 2
  let e := actualSingleMarkDivisorLine_baseChangeIso F u 2
  let H := IsPullback.of_hasPullback (q F) u
  obtain ⟨d,x,hx⟩ := actualGroundPullbackTopSections_clearDenominator P.primeCompl
    H (M F) (actualSingleMarkDivisorLine B 2) e.hom z
  have hChange := actualTrinionFiniteMarkEvaluation_baseChange F R' x
  have hh := hChange.symm.trans (congrArg (actualTrinionFiniteMarkEvaluation B) hx.symm)
  rw [map_smul, hz] at hh
  refine ⟨d,x,?_,?_⟩
  · have he := congrArg Prod.fst hh
    change _ = algebraMap R R' (d : R) * algebraMap R R' y.1 at he
    rwa [← map_mul] at he
  · have he := congrArg Prod.snd hh
    change _ = algebraMap R R' (d : R) * algebraMap R R' y.2 at he
    rwa [← map_mul] at he

end WP.AlgebraicGeometry.MarkedCurves
