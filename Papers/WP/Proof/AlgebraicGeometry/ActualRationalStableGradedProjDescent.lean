import Papers.WP.Proof.AlgebraicGeometry.AffineGradedProjEffectiveDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableMarkedEffectivity

/-! The compatible original stable marked projective family is recovered
on the actual Proj of its descended graded coordinate algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  [Module.FaithfullyFlat R S]
  (D : AffineAlgebraDescentDatum R S A) (G : ℕ → Submodule S A) [GradedAlgebra G]
  (hD : ∀ k ⦃a : A⦄, a ∈ G k → D.coaction a ∈ ((G k).restrictScalars R).baseChange S)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "B" => D.invariantGrade G
local notation "q" => gradedProjToCoefficients B

set_option maxHeartbeats 1000000 in
-- Keep the literal Proj comparison and the original ordered section data.
/-- A stable marked projective family with compatible graded coordinates in arbitrary degrees
descends to the actual original rational coefficient scheme. -/
theorem exists_original_stable_marked_family_of_graded_fppf_recovery_allDegrees
    [LocallyOfFinitePresentation u]
    (qR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℚ)) {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (e : Proj G ≅ F.prestable.curve)
    (he : e.hom ≫ F.prestable.projection = gradedProjToCoefficients G)
    (hMark : let _ := D.invariantGradedAlgebra G hD
      let a := (D.invariantProjPullbackIso_allDegrees G hD ≪≫ e).inv
      ∀ i, pullback.fst u u ≫ (F.prestable.marks i ≫ a) ≫ pullback.fst q u =
        pullback.snd u u ≫ (F.prestable.marks i ≫ a) ≫ pullback.fst q u) :
    let _ := D.invariantGradedAlgebra G hD
    ∃ (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (hX : H.prestable.curve = Proj B),
      H.prestable.projection = eqToHom hX ≫ q ∧ Nonempty (cartesianStableFamily H u ≅ F) := by
  let _ := D.invariantGradedAlgebra G hD
  let _ : Surjective u := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let _ : Flat u := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let a := D.invariantProjPullbackIso_allDegrees G hD ≪≫ e
  have hA : a.hom ≫ F.prestable.projection = pullback.snd q u := by
    rw [Iso.trans_hom, Category.assoc, he]
    exact D.invariantProjPullbackIso_allDegrees_over G hD
  have hOver : a.inv ≫ pullback.snd q u = F.prestable.projection := by
    rw [← hA, a.inv_hom_id_assoc]
  exact exists_original_stableMarkedFamily_of_fppf_scheme_recovery qR q u F a.symm hOver hMark

section DegreeOne

variable (hGen : ∀ k, G k = G 1 ^ k)

set_option maxHeartbeats 1000000 in
-- Keep the literal Proj comparison and the original ordered section data.
/-- A stable marked projective family with compatible graded coordinates
descends to the actual original rational coefficient scheme. -/
theorem exists_original_stable_marked_family_of_graded_fppf_recovery
    [LocallyOfFinitePresentation u]
    (qR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℚ)) {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (e : Proj G ≅ F.prestable.curve)
    (he : e.hom ≫ F.prestable.projection = gradedProjToCoefficients G)
    (hMark : let _ := D.invariantGradedAlgebra G hD
      let a := (D.invariantProjPullbackIso G hD hGen ≪≫ e).inv
      ∀ i, pullback.fst u u ≫ (F.prestable.marks i ≫ a) ≫ pullback.fst q u =
        pullback.snd u u ≫ (F.prestable.marks i ≫ a) ≫ pullback.fst q u) :
    let _ := D.invariantGradedAlgebra G hD
    ∃ (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (hX : H.prestable.curve = Proj B),
      H.prestable.projection = eqToHom hX ≫ q ∧ Nonempty (cartesianStableFamily H u ≅ F) := by
  let _ := D.invariantGradedAlgebra G hD
  let _ : Surjective u := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let _ : Flat u := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let a := D.invariantProjPullbackIso G hD hGen ≪≫ e
  have hA : a.hom ≫ F.prestable.projection = pullback.snd q u := by
    rw [Iso.trans_hom, Category.assoc, he]
    exact D.invariantProjPullbackIso_over G hD hGen
  have hOver : a.inv ≫ pullback.snd q u = F.prestable.projection := by
    rw [← hA, a.inv_hom_id_assoc]
  exact exists_original_stableMarkedFamily_of_fppf_scheme_recovery qR q u F a.symm hOver hMark

end DegreeOne

end WP.AlgebraicGeometry.MarkedCurves
