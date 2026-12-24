import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionLocalCoverChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicLiftAfterLocalCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicProjPrimeSectionLifts

/-! From actual finite projections on local covers to the relative logarithmic Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev Z := Spec (CommRingCat.of R)
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev D (z : Z (R := R)) := Localization.AtPrime z.asIdeal
private abbrev b (z : Z (R := R)) := Spec.algebraMap R (D z)
private abbrev first (z : Z (R := R)) := pullback.fst (q F) (b z)
private abbrev localOpen (z : Z (R := R)) (i : Fin A.size) := first F z ⁻¹ᵁ O F A i
private abbrev frame (z : Z (R := R)) :=
  actualRankOneFrame_pullback (O F A) A.frame (first F z) (Iso.refl _) A.covers
private abbrev coeff (z : Z (R := R)) (i j : Fin A.size) :
    Γ(pullback (q F) (b z), localOpen F A z i ⊓ localOpen F A z j) :=
  actualOpenFrameTransition (localOpen F A z) (frame F A z) i j

set_option maxHeartbeats 2200000 in
-- Reconcile the geometric family and the original localization in their literal frames.
/-- Every sufficiently high logarithmic power on the genuine residue
fibre lifts over the original prime localization. -/
theorem exists_actualStableLogarithmicPrimeSectionLifts_of_cover
    (hRange : 2 < 2 * g + n) (z : Z (R := R))
    (hProj : ActualFiniteProjectionAfterLocalCover (pullback.snd (q F) (b z))) :
    ∃ m : ℕ, ∀ d, m ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (localOpen F A z) (coeff F A z)
        (actualAffineFibreToPrimeLocalization (q F) z) d) := by
  let : Algebra ℚ (D z) := ((algebraMap R (D z)).comp (algebraMap ℚ R)).toAlgebra
  let G := cartesianStableFamily F (b z)
  let E := actualStableLogarithmicFramesOfBaseChange F A (b z)
  obtain ⟨T, hT, t, hff, ρ, e, hfin, he⟩ := hProj
  let : IsLocalRing T := hT
  let : IsFinite e := hfin
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicPower_lifts_of_localCover G E hRange t hff e he
  let W := localOpen F A z
  have hEq : coeff F A z = (fun i j => (actualOpenFrameTransition W E.frame i j).val) :=
    (actualRankOneFrame_pullback_transition (O F A) A.frame (first F z) (Iso.refl _)
      A.covers).trans (actualStableLogarithmicFramesOfBaseChange_transition F A (b z)).symm
  rw [hEq]
  refine ⟨m, fun d hd => ?_⟩
  let p := (q F).fiberToSpecResidueField z ≫
    Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv
  exact hm d hd z.asIdeal.ResidueField IsLocalRing.residue_surjective
    ((q F).fiber z) (actualAffineFibreToPrimeLocalization (q F) z) p
    (actualAffineFibreToPrimeLocalization_isPullback (q F) z)

/-- The original stable family admits its logarithmic affine positive
cover, in all stable types and in its initially specified frames. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_localCovers
    (hRange : 2 < 2 * g + n)
    (hProj : ∀ z, ActualFiniteProjectionAfterLocalCover (pullback.snd (q F) (b z))) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  choose m hm using fun z =>
    exists_actualStableLogarithmicPrimeSectionLifts_of_cover F A hRange z (hProj z)
  exact actualStableLogarithmicProj_affinePositiveCover_of_primeSectionLiftsAndGeometric F A m hm
    (actualStableRationalGeometricFibresLogProj_hasAffinePositiveCover F hRange)

end WP.AlgebraicGeometry.MarkedCurves
