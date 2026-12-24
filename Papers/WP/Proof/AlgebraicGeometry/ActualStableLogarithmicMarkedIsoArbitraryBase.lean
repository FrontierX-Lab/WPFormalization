import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProj
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjGroundIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatIntoFrames

/-! Functoriality of the logarithmic section Proj for marked families over any affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)

private theorem separated (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :
    G.prestable.curve.IsSeparated := by
  let := G.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from G.prestable.projection]
  infer_instance

private def chosen (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (x : G.prestable.curve) : ActualRelativeCanonicalModuleFrame G.prestable.projection x := by
  let := G.prestable.proper
  let := G.prestable.flat
  let := G.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice_arbitraryBase G.prestable.projection
    (fun K _ i => (G.prestable.geometricFibres K i).nodal) x

/-- Transport of the canonical line along the original isomorphism of total schemes. -/
def actualStableCanonicalModuleLine_familyIso_arbitraryBase :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableCanonicalModuleLine_arbitraryBase F) ≅
      actualStableCanonicalModuleLine_arbitraryBase H := by
  let := separated F
  let := separated H
  exact actualCanonicalModuleAtlasLine_familyIso a.iso a.hom_over (chosen F) (chosen H)

/-- The transport includes the original ordered marking divisor, over the same base. -/
def actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
      actualStableCanonicalLogarithmicLine_arbitraryBase H :=
  actualStableMarkedLogarithmicTwist_familyIso a
    (actualStableCanonicalModuleLine_arbitraryBase F)
    (actualStableCanonicalModuleLine_arbitraryBase H)
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) a)

/-- The marked line arrow agrees with the original Noetherian construction when both apply. -/
theorem actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase_eq
    [IsLocallyNoetherian (Spec (CommRingCat.of R))] :
    actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a =
      actualStableCanonicalLogarithmicLine_familyIso (F₀ := F) (H := H) a := rfl

variable (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase H)

private abbrev O {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (E : ActualStableLogarithmicFiniteFramesArbitraryBase G) (i : Fin E.size) :=
  (E.opens i).val

private abbrev u {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (E : ActualStableLogarithmicFiniteFramesArbitraryBase G) (i j : Fin E.size) :
    Γ(G.prestable.curve, O E i ⊓ O E j) :=
  actualOpenFrameTransition (O E) E.frame i j

private theorem positive {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (E : ActualStableLogarithmicFiniteFramesArbitraryBase G)
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase G E) :
    actualZariskiLineSectionProj_hasPositiveCover (O E) (u E) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

/-- The corresponding map on all powers is an isomorphism of the actual ground algebras. -/
def actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase :
    actualAffineSectionRing F.prestable.projection (O A) (u A) ≃ₐ[R]
      actualAffineSectionRing H.prestable.projection (O B) (u B) :=
  actualRankOneSectionRing_groundIsoOfTotalIso (O A) A.frame (O B) B.frame
    F.prestable.projection H.prestable.projection a.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a)
    A.covers B.covers a.hom_over

/-- The map and its inverse preserve each original homogeneous piece. -/
theorem actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
    (d : ℕ) (x : actualAffineSectionRing F.prestable.projection (O A) (u A)) :
    actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B x ∈
        actualStableLogarithmicSectionAlgebra_grade_arbitraryBase H B d ↔
      x ∈ actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A d := by
  unfold actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase
  apply actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade

/-- The induced isomorphism of the original section Proj schemes. -/
def actualStableLogarithmicGroundProj_markedIso_arbitraryBase :
    Proj (actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A) ≅
      Proj (actualStableLogarithmicSectionAlgebra_grade_arbitraryBase H B) :=
  projectiveIsoOfDegreeAgreement
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B).toRingEquiv
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a A B)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1300000 in
-- Each side keeps its prescribed affine frames and its actual positive-power comparison.
/-- On the reconstructed total curves the graded map recovers exactly the marked isomorphism. -/
theorem actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality
    (hF : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A)
    (hH : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase H B) :
    (actualStableLogarithmicGroundProj_markedIso_arbitraryBase a A B).hom ≫
        (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase H B hH).hom =
      (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A hF).hom ≫ a.iso.inv := by
  let cF := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A hF
  let cH := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase H B hH
  let t := actualStableLogarithmicGroundProj_markedIso_arbitraryBase a A B
  let L := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a
  have hSpec : cH.inv ≫ t.inv = a.iso.hom ≫ cF.inv := by
    let zF := actualAffineSectionRing_groundProjIso F.prestable.projection (O A) (u A)
    let zH := actualAffineSectionRing_groundProjIso H.prestable.projection (O B) (u B)
    let rF := actualZariskiLineSectionProj_comparison (O A) (u A)
      (fun i j => (actualOpenFrameTransition (O A) A.frame i j).isUnit) (positive A hF)
    let rH := actualZariskiLineSectionProj_comparison (O B) (u B)
      (fun i j => (actualOpenFrameTransition (O B) B.frame i j).isUnit) (positive B hH)
    change (rH ≫ zH.inv) ≫ t.inv = a.iso.hom ≫ rF ≫ zF.inv
    rw [Category.assoc]
    exact actualRankOneSectionProj_comparison_groundIsoOfTotalIso
      F.prestable.projection H.prestable.projection (O A) A.frame (O B) B.frame
      a.iso.hom L A.covers B.covers a.hom_over (positive A hF) (positive B hH)
  have hIso : cH.symm ≪≫ t.symm = a.iso ≪≫ cF.symm := Iso.ext hSpec
  exact congrArg Iso.inv hIso

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Transport of affine logarithmic nonvanishing opens from an actual marked model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev coeff {X : Scheme.{0}} {L : X.Modules} {ι : Type} (O : ι → X.Opens)
    (f : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O f i j

variable {R K : Type} [CommRing R] [CommRing K] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev charts {D : Type} [CommRing D]
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n}
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase G) (i : Fin B.size) := (B.opens i).val

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- The actual inverse-image frames and the target frames have the same nonvanishing opens.
/-- Affine pullback of the prescribed logarithmic line transports the original affine
nonvanishing neighbourhoods into any chosen affine frames on the new total curve. -/
theorem actualStableLogarithmicProj_affinePositiveCover_transport_arbitraryBase
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase G)
    (f : G.prestable.curve ⟶ F.prestable.curve) [IsAffineHom f]
    (e : (Scheme.Modules.pullback f).obj (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
      actualStableCanonicalLogarithmicLine_arbitraryBase G)
    (hF : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase G B := by
  let U := fun i => f ⁻¹ᵁ charts A i
  let L := actualRankOneFrame_pullback (charts A) A.frame f e A.covers
  let w := actualZariskiGluedLine_restrictTransition (charts A) (coeff (charts A) A.frame) f
  have hU : iSup U = ⊤ := f.iSup_preimage_eq_top A.covers
  have hw : coeff U L = w :=
    actualRankOneFrame_pullback_transition (charts A) A.frame f e A.covers
  intro y
  obtain ⟨d, hd, s, hs, hy⟩ := actualZariskiLinePowerSections_affineNonvanishingCover_pullback
    (charts A) (coeff (charts A) A.frame) f hF y
  let a := actualZariskiLinePowerSections_pullback (charts A) (coeff (charts A) A.frame) f d s
  obtain ⟨t, ht⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq U hw.symm a
  let z := actualRankOnePowerSections_isoOfSheafIso U L (charts B) B.frame
    (Iso.refl _) hU B.covers d t
  have hz : actualZariskiLinePowerSections_nonvanishing (charts B) (coeff (charts B) B.frame) z =
      actualZariskiLinePowerSections_nonvanishing U (coeff U L) t :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing U L (charts B) B.frame
      (Iso.refl _) hU B.covers t
  refine ⟨d, hd, z, ?_⟩
  let W := actualZariskiLinePowerSections_nonvanishing (charts B) (coeff (charts B) B.frame) z
  change IsAffineOpen W ∧ y ∈ W
  unfold W
  rw [hz, ht]
  exact ⟨hs, hy⟩

variable (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

/-- The actual logarithmic affine cover pulls back even when the ground change is nonflat. -/
theorem actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (cartesianStableFamily F b))
    (hF : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase
      (cartesianStableFamily F b) B :=
  let : IsAffineHom (pullback.fst F.prestable.projection b) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) F.prestable.projection b inferInstance
  actualStableLogarithmicProj_affinePositiveCover_transport_arbitraryBase F A
    (cartesianStableFamily F b) B (pullback.fst F.prestable.projection b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b) hF

variable {G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n}
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase G)
    (e : G ≅ cartesianStableFamily F b)

include e in
/-- A marked isomorphism to the Cartesian family suffices to carry the affine positive cover
from a model, with no compatibility assumed between the two original choices of frames. -/
theorem actualStableLogarithmicProj_affinePositiveCover_cartesianIso_arbitraryBase
    (hF : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase G B := by
  let H := cartesianStableFamily F b
  let C := actualStableLogarithmicFiniteFrames_arbitraryBase H
  have hC := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase F A b C hF
  exact actualStableLogarithmicProj_affinePositiveCover_transport_arbitraryBase H C G B
    e.hom.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := H) (H := G) e.hom) hC

end WP.AlgebraicGeometry.MarkedCurves

end

/-! The original arbitrarily framed logarithmic Proj square on a flat map of affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev windows {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F) (i : Fin A.size) :=
  (A.opens i).val

private abbrev transition {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F) (i j : Fin A.size) :
    Γ(F.prestable.curve, windows A i ⊓ windows A j) :=
  actualOpenFrameTransition (windows A) A.frame i j

private theorem projectionPositiveCover {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    actualZariskiLineSectionProj_hasPositiveCover (windows A) (transition A) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "changed" => cartesianStableFamily F b
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A

local notation "recon" => actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
local notation "flatIso" => actualStableLogarithmicGroundProj_flatIso_arbitraryBase

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
-- This compares the two presentation maps with scalar extension of the original section ring.
/-- After reconstructing the actual total curves, the flat graded change is exactly the
projection of the marked Cartesian family to the original total curve. -/
theorem actualStableLogarithmicGroundProj_flatIso_arbitraryBase_toSource
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A)
    (h' : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase changed B) :
    (flatIso F A B).hom ≫ (recon changed B h').hom ≫ pullback.fst F.prestable.projection b =
      gradedProjScalarChange (S := K) grade ≫ (recon F A h).hom := by
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  let p := pullback.snd q b
  let f := pullback.fst q b
  let z₁ := actualAffineSectionRing_groundProjIso q (windows A) (transition A)
  let z₂ := actualAffineSectionRing_groundProjIso p (windows B) (transition B)
  let r₁ := actualZariskiLineSectionProj_comparison (windows A) (transition A)
    (fun i j => (actualOpenFrameTransition (windows A) A.frame i j).isUnit)
    (projectionPositiveCover A h)
  let r₂ := actualZariskiLineSectionProj_comparison (windows B) (transition B)
    (fun i j => (actualOpenFrameTransition (windows B) B.frame i j).isUnit)
    (projectionPositiveCover B h')
  let c₁ := recon F A h
  let c₂ := recon changed B h'
  let Q := flatIso F A B
  let s := gradedProjScalarChange (S := K) grade
  have h₀ : r₂ ≫ (Q ≪≫ z₂).inv ≫ s ≫ z₁.hom = f ≫ r₁ :=
    actualRankOneSectionProj_comparison_flatIntoFrames q p f (IsPullback.of_hasPullback q b)
      (windows A) A.frame (windows B) B.frame
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
      A.covers B.covers (projectionPositiveCover A h) (projectionPositiveCover B h')
  have h₁ : c₂.inv ≫ Q.inv ≫ s = f ≫ c₁.inv := by
    apply (cancel_mono z₁.hom).mp
    change ((r₂ ≫ z₂.inv) ≫ Q.inv ≫ s) ≫ z₁.hom = (f ≫ r₁ ≫ z₁.inv) ≫ z₁.hom
    simpa only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₀
  change Q.hom ≫ c₂.hom ≫ f = s ≫ c₁.hom
  apply (cancel_mono c₁.inv).mp
  simp only [Category.assoc]
  rw [← h₁, c₂.hom_inv_id_assoc, Q.hom_inv_id_assoc, c₁.hom_inv_id, Category.comp_id]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- The first leg is read on the total scheme, the second on the original affine ground.
/-- The actual two projections give the original Cartesian square over arbitrary affine bases. -/
theorem actualStableLogarithmicGroundProj_flatIso_arbitraryBase_isPullback
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A) :
    let h' := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase F A b B h
    IsPullback ((flatIso F A B).hom ≫ (recon changed B h').hom ≫
        pullback.fst F.prestable.projection b)
      (gradedProjToCoefficients (fun d => (grade d).baseChange K)) F.prestable.projection b := by
  intro h'
  rw [actualStableLogarithmicGroundProj_flatIso_arbitraryBase_toSource F A B h h']
  refine (gradedProjScalarChange_isPullback_allDegrees (S := K) grade).of_iso (Iso.refl _)
    (recon F A h) (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  exact (actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F A h).symm

end WP.AlgebraicGeometry.MarkedCurves

end
