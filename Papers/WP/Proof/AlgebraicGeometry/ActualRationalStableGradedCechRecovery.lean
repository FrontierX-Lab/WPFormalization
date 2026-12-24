import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableMarkedCechRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantProjProjection

/-! An actual graded description of the marked affine overlap recovers
the original stable marked Čech datum on the invariant Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Module.FaithfullyFlat R S]
    (D : Datum (R := R) (S := S) (A := A)) (G : ℕ → Submodule S A) [GradedAlgebra G]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.toDescent.coaction a ∈ ((G n).restrictScalars R).baseChange S)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "I" => D.toDescent.invariantGrade G
local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "leftGrade" => (fun n => Submodule.baseChange Pair (G n))
local notation "rightGrade" => (fun n => Submodule.baseChange Pair₂ (G n))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- The compatibility is computed on the actual graded and Cartesian comparisons.
/-- When the original marked overlap is represented by its graded comparison,
the actual invariant Proj recovers its total curve, ordered marks and transition. -/
theorem exists_original_stableMarkedFamily_of_gradedCechRecovery
    [LocallyOfFinitePresentation u]
    (qR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℚ)) {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (a : cartesianStableFamily F leftLeg ≅ cartesianStableFamily F rightLeg)
    (e : Proj G ≅ F.prestable.curve)
    (hE : e.hom ≫ F.prestable.projection = gradedProjToCoefficients G)
    (comparison : (Pair ⊗[S] A) ≃ₐ[R] (Pair₂ ⊗[S] A))
    (hT : D.transition = normalizedOverlapTransition comparison)
    (he : ∀ k : Pair, comparison (algebraMap Pair (Pair ⊗[S] A) k) =
      algebraMap Pair₂ (Pair₂ ⊗[S] A) (show Pair₂ from k))
    (hGrade : ∀ k x, comparison x ∈ rightGrade k ↔ x ∈ leftGrade k)
    (eL : Proj leftGrade ≅ pullback F.prestable.projection leftLeg)
    (eR : Proj rightGrade ≅ pullback F.prestable.projection rightLeg)
    (hL : eL.hom ≫ pullback.fst F.prestable.projection leftLeg =
      gradedProjScalarChange (S := Pair) G ≫ e.hom)
    (hR : eR.hom ≫ pullback.fst F.prestable.projection rightLeg =
      gradedProjScalarChange (S := Pair₂) G ≫ e.hom)
    (hPair : eL.hom ≫ a.hom.iso.hom =
      (projectiveIsoOfDegreeAgreement comparison.toRingEquiv hGrade).hom ≫ eR.hom) :
    let := D.toDescent.invariantGradedAlgebra G hD
    ∃ (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
      (hX : H.prestable.curve = Proj I) (b : F ≅ cartesianStableFamily H u),
      H.prestable.projection = eqToHom hX ≫ gradedProjToCoefficients I ∧
        (cartesianStableFamilyFunctor leftLeg).mapIso b ≪≫ stableMarkedCartesianCechTransition u H =
          a ≪≫ (cartesianStableFamilyFunctor rightLeg).mapIso b := by
  let := D.toDescent.invariantGradedAlgebra G hD
  let _ : Surjective u := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let _ : Flat u := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let p := F.prestable.projection
  let q := gradedProjToCoefficients I
  let k := D.toDescent.invariantProjPullbackIso_allDegrees G hD
  let v := (k ≪≫ e).symm
  let t := v.hom ≫ pullback.fst q u
  let j := D.toDescent.invariantProjProjection G hD
  have hv : v.hom ≫ pullback.snd q u = p := by
    have hk := D.toDescent.invariantProjPullbackIso_allDegrees_over G hD
    change (e.inv ≫ k.inv) ≫ pullback.snd q u = p
    rw [Category.assoc, ← hk, k.inv_hom_id_assoc, ← hE, e.inv_hom_id_assoc]
  have hj : e.hom ≫ t = j := by
    change e.hom ≫ (e.inv ≫ k.inv) ≫ pullback.fst q u = j
    rw [Category.assoc e.inv, e.hom_inv_id_assoc]
    exact D.toDescent.invariantProjPullbackIso_allDegrees_inv_fst G hD
  have hLt : eL.hom ≫ pullback.fst p leftLeg ≫ t = gradedProjScalarChange (S := Pair) G ≫ j := by
    rw [← Category.assoc eL.hom, hL, Category.assoc, hj]
  have hRt : eR.hom ≫ pullback.fst p rightLeg ≫ t = gradedProjScalarChange (S := Pair₂) G ≫ j := by
    rw [← Category.assoc eR.hom, hR, Category.assoc, hj]
  have hTotal : a.hom.iso.hom ≫ pullback.fst p rightLeg ≫ t = pullback.fst p leftLeg ≫ t := by
    apply (cancel_epi eL.hom).mp
    rw [← Category.assoc eL.hom, hPair, Category.assoc, hRt, hLt]
    exact invariantProjProjection_overlap D G hD comparison hT he hGrade
  exact exists_original_stableMarkedFamily_compatible_of_fppf_totalCechRecovery
    F q u qR a v hv hTotal

end WP.AlgebraicGeometry.MarkedCurves
