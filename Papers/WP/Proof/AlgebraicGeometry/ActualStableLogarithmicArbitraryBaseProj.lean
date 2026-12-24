import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingBaseChange

/-! The actual stable logarithmic section Proj over an arbitrary affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) : (X F).Opens := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j

/-- The actual ground grading of the stable logarithmic section ring. -/
abbrev actualStableLogarithmicSectionAlgebra_grade_arbitraryBase :=
  actualAffineSectionRing_grade (q F) (O F A) (u F A)

/-- A positive power of the actual logarithmic line supplies an affine
nonvanishing neighbourhood at each original point. -/
def actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase : Prop :=
  ∀ x : X F, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (O F A) (u F A) d),
    IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (O F A) (u F A) s) ∧
      x ∈ actualZariskiLinePowerSections_nonvanishing (O F A) (u F A) s

private theorem hPositive
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    actualZariskiLineSectionProj_hasPositiveCover (O F A) (u F A) := by
  intro x
  obtain ⟨d, hd, s, -, hs⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
  exact ⟨d, hd, s, i, hi⟩

private abbrev hUnit (i j : Fin A.size) := (actualOpenFrameTransition (O F A) A.frame i j).isUnit

private def comparisonIso
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    X F ≅ Proj (actualZariskiLineSectionRing_grade (O F A) (u F A)) := by
  let : IsProper (q F) := F.prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let c := actualZariskiLineSectionProj_comparison (O F A) (u F A) (hUnit F A) (hPositive F A h)
  let : IsIso c := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover (O F A) (u F A)
    (fun i => by
      change IsAffineOpen ((⊤ : (X F).Opens) ⊓ O F A i)
      rw [top_inf_eq]
      exact (A.opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : (X F).Opens) ⊓ (O F A i ⊓ O F A j))
      rw [top_inf_eq]
      exact (A.opens i).property.inf (A.opens j).property)
    (hUnit F A) (q F) h
  exact asIso c

/-- The stable family over an arbitrary affine base is recovered from its
own logarithmic section Proj when the actual affine positive cover exists. -/
def actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    Proj (actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A) ≅ X F :=
  actualAffineSectionRing_groundProjIso (q F) (O F A) (u F A) ≪≫ (comparisonIso F A h).symm

/-- The reconstruction has the original projection to the original affine base. -/
theorem actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A h).hom ≫ q F =
      gradedProjToCoefficients (actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A) := by
  let p := q F
  let a := comparisonIso F A h
  have ha : a.hom ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade (O F A) (u F A)) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appTop) = p := by
    change actualZariskiLineSectionProj_comparison (O F A) (u F A) (hUnit F A)
      (hPositive F A h) ≫ _ = p
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over, Spec.map_comp,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have ha' : a.inv ≫ p = _ :=
    (congrArg (fun t : X F ⟶ Spec (CommRingCat.of R) => a.inv ≫ t) ha.symm).trans
      (a.inv_hom_id_assoc _)
  change ((actualAffineSectionRing_groundProjIso p (O F A) (u F A)).hom ≫ a.inv) ≫ p = _
  rw [Category.assoc, ha']
  exact actualAffineSectionRing_groundProjIso_toBase p (O F A) (u F A)

section Flat

variable {K : Type} [CommRing K] [Algebra R K] [Module.Flat R K]

private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev Y := cartesianStableFamily F (b (R := R) (K := K))
private abbrev G := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A
private abbrev GK (d : ℕ) := (G F A d).baseChange K

private abbrev framedRing := actualAffineSectionRing (q F) (O F A) (u F A)

private abbrev flatFramesRingIso
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (Y (K := K) F)) :
    K ⊗[R] framedRing F A ≃ₐ[K] framedRing (Y (K := K) F) B := by
  let p := pullback.snd (q F) (b (R := R) (K := K))
  let f := pullback.fst (q F) (b (R := R) (K := K))
  let : IsProper (q F) := F.prestable.proper
  let e := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F (b (R := R) (K := K))
  let H := IsPullback.of_hasPullback (q F) (b (R := R) (K := K))
  exact actualRankOneSectionRing_flatBaseChangeIntoFrames
    (O F A) A.frame (O (Y (K := K) F) B) B.frame p f e
    A.covers B.covers (q F) H

private theorem flatFramesRingIso_mem_grade
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (Y (K := K) F))
    (d : ℕ) (s : K ⊗[R] framedRing F A) :
    flatFramesRingIso F A B s ∈ G (Y (K := K) F) B d ↔ s ∈ GK (K := K) F A d := by
  let p := pullback.snd (q F) (b (R := R) (K := K))
  let f := pullback.fst (q F) (b (R := R) (K := K))
  let : IsProper (q F) := F.prestable.proper
  let e := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F (b (R := R) (K := K))
  let H := IsPullback.of_hasPullback (q F) (b (R := R) (K := K))
  exact actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade
    (O F A) A.frame (O (Y (K := K) F) B) B.frame p f e
    A.covers B.covers (q F) H d s

/-- The actual logarithmic Proj of the original pulled marked family
is the flat scalar extension in the original degree-by-degree grading. -/
def actualStableLogarithmicGroundProj_flatIso_arbitraryBase
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (Y (K := K) F)) :
    Proj (GK (K := K) F A) ≅ Proj (G (Y (K := K) F) B) :=
  projectiveIsoOfDegreeAgreement (flatFramesRingIso F A B).toRingEquiv
    (flatFramesRingIso_mem_grade F A B)

/-- The original flat Proj comparison preserves the affine base morphism. -/
theorem actualStableLogarithmicGroundProj_flatIso_over_arbitraryBase
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (Y (K := K) F)) :
    (actualStableLogarithmicGroundProj_flatIso_arbitraryBase F A B).hom ≫
      gradedProjToCoefficients (G (Y (K := K) F) B) =
        gradedProjToCoefficients (GK (K := K) F A) :=
  gradedProjAlgebraEquiv_over (flatFramesRingIso F A B) (flatFramesRingIso_mem_grade F A B)

/-- The original logarithmic Proj commutes with arbitrary flat affine base change. -/
def actualStableLogarithmicGroundProj_flatPullbackIso_arbitraryBase
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (Y (K := K) F)) :
    Proj (G (Y (K := K) F) B) ≅ pullback (gradedProjToCoefficients (G F A)) (b (R := R) (K := K)) :=
  (actualStableLogarithmicGroundProj_flatIso_arbitraryBase F A B).symm ≪≫
    (gradedProjScalarChange_isPullback_allDegrees (S := K) (G F A)).isoPullback

end Flat

end WP.AlgebraicGeometry.MarkedCurves
