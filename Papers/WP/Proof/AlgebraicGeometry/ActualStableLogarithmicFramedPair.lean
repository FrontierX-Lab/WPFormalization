import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechComparisonFromFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechOriginalProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableGradedCechRecovery

/-! The two genuine flat frame maps of a stable marked overlap over arbitrary coefficient rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {g n : ℕ}

section Ring

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev cover {D : Type} [CommRing D]
    {H : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n}
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase H) (i : Fin B.size) := (B.opens i).val

private abbrev transition (i j : Fin A.size) : Γ(F.prestable.curve, cover A i ⊓ cover A j) :=
  actualOpenFrameTransition (cover A) A.frame i j

/-- The actual affine section algebra of the original line in the provided frames. -/
abbrev actualStableLogarithmicSectionAlgebra_arbitraryBase :=
  actualAffineSectionRing F.prestable.projection (cover A) (transition F A)

end Ring

local notation "coeff" => actualStableLogarithmicSectionAlgebra_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase

private theorem projectiveOfSameEquiv
    {D X Y σ τ : Type} [CommRing D] [CommRing X] [CommRing Y]
    [Algebra D X] [Algebra D Y] [SetLike σ X] [AddSubgroupClass σ X]
    [SetLike τ Y] [AddSubgroupClass τ Y]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    (e f : X ≃ₐ[D] Y)
    (he : ∀ d x, e x ∈ H d ↔ x ∈ G d) (hf : ∀ d x, f x ∈ H d ↔ x ∈ G d)
    (h : e = f) :
    projectiveIsoOfDegreeAgreement e.toRingEquiv he =
      projectiveIsoOfDegreeAgreement f.toRingEquiv hf := by
  subst f
  rfl

section Flat

variable {K : Type} [CommRing K] [Algebra R K] [Module.Flat R K]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "changed" => cartesianStableFamily F b

variable (B : ActualStableLogarithmicFiniteFramesArbitraryBase
  (cartesianStableFamily F (Spec.algebraMap R K)))

/-- The actual flat tensor comparison on the prescribed affine frames. -/
def actualStableLogarithmicFlatSections :
    K ⊗[R] coeff F A ≃ₐ[K] coeff changed B := by
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  exact actualRankOneSectionRing_flatBaseChangeIntoFrames
    (cover A) A.frame (cover B) B.frame (pullback.snd q b) (pullback.fst q b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
    A.covers B.covers q (IsPullback.of_hasPullback q b)

/-- The comparison reads each original degree on the same two actual systems of frames. -/
theorem actualStableLogarithmicFlatSections_mem_grade (d : ℕ) (x : K ⊗[R] coeff F A) :
    actualStableLogarithmicFlatSections (K := K) F A B x ∈ grade changed B d ↔
      x ∈ (grade F A d).baseChange K := by
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  exact actualRankOneSectionRing_flatBaseChangeIntoFrames_mem_grade
    (cover A) A.frame (cover B) B.frame (pullback.snd q b) (pullback.fst q b)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
    A.covers B.covers q (IsPullback.of_hasPullback q b) d x

/-- Proj of the explicit flat comparison is the actual chosen geometric flat isomorphism. -/
theorem actualStableLogarithmicFlatSections_proj :
    projectiveIsoOfDegreeAgreement
      (actualStableLogarithmicFlatSections (K := K) F A B).toRingEquiv
      (actualStableLogarithmicFlatSections_mem_grade (K := K) F A B) =
      actualStableLogarithmicGroundProj_flatIso_arbitraryBase (K := K) F A B := by
  unfold actualStableLogarithmicGroundProj_flatIso_arbitraryBase
  exact projectiveOfSameEquiv (actualStableLogarithmicFlatSections (K := K) F A B)
    _ (actualStableLogarithmicFlatSections_mem_grade (K := K) F A B) _ rfl

end Flat

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "l" => pullback.fst u u
local notation "r" => pullback.snd u u

variable [Module.Flat R S] (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
      cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))

local notation "L" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "rightFamily" => cartesianStableFamily F (affineOverlapRight R S)
local notation "act" =>
  MarkedFamilyIso.symm (Iso.hom (actualAffineStableCechTransition F a))

variable (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (affineOverlapLeft R S)))
    (C : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (affineOverlapRight R S)))

local instance : Algebra R (coeff F A) :=
  ((algebraMap S (coeff F A)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (coeff F A) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local notation "leftChange" =>
  actualStableLogarithmicFlatSections (K := Pair) F A B
local notation "rightChange" =>
  actualStableLogarithmicFlatSections (K := Pair₂) F A C
local notation "arrow" =>
  actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase
    (F := L) (H := rightFamily) act B C

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1300000 in
-- Use the two multiplication actions of S on the common tensor base without identifying them.
/-- The actual overlap of the ordered marked families acts on both graded tensor rings.
The coefficient map, its scalar law and its frame square are constructed together. -/
def actualStableLogarithmicFramedPair :
    ActualFramedPairComparison (grade F A) leftChange arrow rightChange :=
  actualFramedPairComparison (grade F A) leftChange arrow rightChange (fun _ => rfl)
    (fun d x => x ∈ grade L B d) (fun d x => x ∈ grade rightFamily C d)
    (actualStableLogarithmicFlatSections_mem_grade (K := Pair) F A B)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
      (F := L) (H := rightFamily) act B C)
    (actualStableLogarithmicFlatSections_mem_grade (K := Pair₂) F A C)

end WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves

section Coordinates

variable {X Y Z T : Scheme.{0}} (q : X ⟶ T) (f : Y ⟶ T) (v : Z ⟶ T)
    (e : Y ≅ Z) (h : e.hom ≫ v = f)

include h in
private theorem afterCoordinates :
    IsPullback (pullback.fst q f) (pullback.snd q f ≫ e.hom) q v :=
  (IsPullback.of_hasPullback q f).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans h.symm)

private def legCoordinates : pullback q f ≅ pullback q v :=
  (afterCoordinates q f v e h).isoPullback

private theorem legCoordinates_hom :
    (legCoordinates q f v e h).hom = markedCartesianRestriction q v e.hom f h := by
  apply pullback.hom_ext
  · exact (afterCoordinates q f v e h).isoPullback_hom_fst.trans
      (markedCartesianRestriction_fst _ _ _ _ _).symm
  · exact (afterCoordinates q f v e h).isoPullback_hom_snd.trans (pullback.lift_snd _ _ _).symm

end Coordinates

section Leg

variable {S K : Type} [CommRing S] [CommRing K] [Algebra S K] [Module.Flat S K]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A)

local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap S K))
local notation "E" => cartesianStableFamily F p
local notation "G" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A

variable (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (Spec.algebraMap S K)))
    {T : Scheme.{0}} (v : T ⟶ Spec (CommRingCat.of S))
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = Spec.algebraMap S K)

/-- Affine coordinates on an overlap leg give the original pulled total curve. -/
def actualStableLogarithmicFramedLeg :
    Proj (fun d => (G d).baseChange K) ≅ pullback F.prestable.projection v :=
  actualStableLogarithmicGroundProj_flatIso_arbitraryBase F A B ≪≫
    actualStableLogarithmicGroundProj_reconstruction_arbitraryBase E B
      (actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase F A p B h) ≪≫
        legCoordinates F.prestable.projection p v c hc

/-- The original projection to the given stable curve is the genuine Proj scalar map. -/
theorem actualStableLogarithmicFramedLeg_toSource :
    (actualStableLogarithmicFramedLeg F A h B v c hc).hom ≫
      pullback.fst F.prestable.projection v =
    gradedProjScalarChange (S := K) G ≫
      (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A h).hom := by
  simp only [actualStableLogarithmicFramedLeg, Iso.trans_hom, Category.assoc,
    legCoordinates_hom, markedCartesianRestriction_fst]
  exact actualStableLogarithmicGroundProj_flatIso_arbitraryBase_toSource F A B h _

end Leg

private theorem transferSquare
    {A B C D σ τ υ ρ : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    [SetLike υ C] [AddSubgroupClass υ C] [SetLike ρ D] [AddSubgroupClass ρ D]
    {G : ℕ → σ} {H : ℕ → τ} {I : ℕ → υ} {J : ℕ → ρ}
    [GradedRing G] [GradedRing H] [GradedRing I] [GradedRing J]
    (l : A ≃+* B) (m : B ≃+* D) (t : A ≃+* C) (r : C ≃+* D)
    (hl : ∀ d x, l x ∈ H d ↔ x ∈ G d) (hm : ∀ d x, m x ∈ J d ↔ x ∈ H d)
    (ht : ∀ d x, t x ∈ I d ↔ x ∈ G d) (hr : ∀ d x, r x ∈ J d ↔ x ∈ I d)
    (h : ∀ x, m (l x) = r (t x)) :
    (projectiveIsoOfDegreeAgreement l hl).hom ≫ (projectiveIsoOfDegreeAgreement m hm).hom =
      (projectiveIsoOfDegreeAgreement t ht).hom ≫
        (projectiveIsoOfDegreeAgreement r hr).hom := by
  have hIso : projectiveIsoOfDegreeAgreement l hl ≪≫ projectiveIsoOfDegreeAgreement m hm =
      projectiveIsoOfDegreeAgreement t ht ≪≫ projectiveIsoOfDegreeAgreement r hr := by
    rw [← projectiveIsoOfDegreeAgreement_trans, ← projectiveIsoOfDegreeAgreement_trans]
    congr 1
    exact RingEquiv.ext h
  exact congrArg Iso.hom hIso

private theorem composedOriginalSquare {U V W D P Q X Y : Scheme.{0}}
    (l : U ⟶ V) (m : V ⟶ W) (e : U ⟶ D) (r : D ⟶ W)
    (c : V ⟶ P) (d : W ⟶ Q) (t : P ⟶ Q) (x : P ⟶ X) (y : Q ⟶ Y) (z : X ⟶ Y)
    (h₀ : l ≫ m = e ≫ r) (h₁ : m ≫ d = c ≫ t) (h₂ : t ≫ y = x ≫ z) :
    (l ≫ c ≫ x) ≫ z = e ≫ r ≫ d ≫ y := by
  rw [Category.assoc, Category.assoc, ← h₂, ← Category.assoc c, ← h₁,
    Category.assoc m, ← Category.assoc l m, h₀, Category.assoc]

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "L" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "H" => cartesianStableFamily F (affineOverlapRight R S)

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (affineOverlapLeft R S)))
    (C : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (affineOverlapRight R S)))

private abbrev coordinateIso := (affineOverlap_isPullback R S).isoPullback

omit [Module.Flat R S] in
private theorem hRight :
    (coordinateIso (R := R) (S := S)).hom ≫ rightLeg =
      Spec.map (CommRingCat.ofHom (algebraMap S Pair₂)) :=
  (affineOverlap_isPullback R S).isoPullback_hom_snd.trans (affineOverlapRight_eq_scalarMap R S)

local notation "data" => actualStableLogarithmicFramedPair F A a B C

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
-- The right coordinate map carries the other literal scalar inclusion.
/-- The overlap comparison for arbitrary affine ground rings recovers the actual
original marked arrow on the two geometric Cartesian curves. -/
theorem actualStableLogarithmicFramedPair_original :
    (actualStableLogarithmicFramedLeg (K := Pair) F A h B leftLeg
      (coordinateIso (R := R) (S := S)) (affineOverlap_isPullback R S).isoPullback_hom_fst).hom ≫
        a.hom.iso.hom =
      (projectiveIsoOfDegreeAgreement (data).map.toRingEquiv (data).grade).hom ≫
        (actualStableLogarithmicFramedLeg (K := Pair₂) F A h C rightLeg
          (coordinateIso (R := R) (S := S)) (hRight (R := R) (S := S))).hom := by
  let t := actualAffineStableCechTransition F a
  let b := t.hom.symm
  let e := actualStableLogarithmicFramedPair F A a B C
  let e₁ := actualStableLogarithmicGroundProj_flatIso_arbitraryBase (K := Pair) F A B
  let e₂ := actualStableLogarithmicGroundProj_flatIso_arbitraryBase (K := Pair₂) F A C
  let i := actualStableLogarithmicGroundProj_markedIso_arbitraryBase b B C
  let j := projectiveIsoOfDegreeAgreement e.map.toRingEquiv e.grade
  have hi : e₁.hom ≫ i.hom = j.hom ≫ e₂.hom := by
    dsimp only [e₁, e₂]
    rw [← actualStableLogarithmicFlatSections_proj (K := Pair) F A B,
      ← actualStableLogarithmicFlatSections_proj (K := Pair₂) F A C]
    exact transferSquare (actualStableLogarithmicFlatSections (K := Pair) F A B).toRingEquiv
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b B C).toRingEquiv
      e.map.toRingEquiv (actualStableLogarithmicFlatSections (K := Pair₂) F A C).toRingEquiv
      (actualStableLogarithmicFlatSections_mem_grade (K := Pair) F A B)
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade b B C)
      e.grade (actualStableLogarithmicFlatSections_mem_grade (K := Pair₂) F A C) e.square
  let hL := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    F A (affineOverlapLeft R S) B h
  let hR := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    F A (affineOverlapRight R S) C h
  let c := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase L B hL
  let d := actualStableLogarithmicGroundProj_reconstruction_arbitraryBase H C hR
  have hm : i.hom ≫ d.hom = c.hom ≫ t.hom.iso.hom :=
    actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality b B C hL hR
  simp only [actualStableLogarithmicFramedLeg, Iso.trans_hom, legCoordinates_hom]
  exact composedOriginalSquare e₁.hom i.hom j.hom e₂.hom c.hom d.hom t.hom.iso.hom
    (actualAffineStableCechLeftTotalMap (R := R) F)
    (actualAffineStableCechRightTotalMap (R := R) F) a.hom.iso.hom hi hm
    (actualAffineStableCechTransition_originalTotal F a)

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Recovery on the invariant Proj over an arbitrary rational affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S

variable (e : ((S ⊗[R] S) ⊗[S] A) ≃ₐ[R] (RightOverlapScalarRing R S ⊗[S] A))
    (he : ∀ k : S ⊗[R] S, e (algebraMap (S ⊗[R] S) ((S ⊗[R] S) ⊗[S] A) k) =
      algebraMap (RightOverlapScalarRing R S) (RightOverlapScalarRing R S ⊗[S] A)
        (show RightOverlapScalarRing R S from k))
    (ht : ∀ z : S ⊗[R] (S ⊗[R] A),
      let L := Algebra.TensorProduct.map (AlgHom.id S S) (normalizedOverlapTransition e).toAlgHom
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z))

/-- The full tensor criterion supplies the diagonal of the actual normalized comparison. -/
def actualAffineCechDatumOfFramedComparison : Datum (R := R) (S := S) (A := A) where
  transition := normalizedOverlapTransition e
  sourceScalar := normalizedOverlapTransition_sourceScalar e he
  targetScalar := normalizedOverlapTransition_targetScalar e he
  diagonal := diagonal_of_normalizedTriple (normalizedOverlapTransition e)
    (normalizedOverlapTransition_sourceScalar e he)
    (normalizedOverlapTransition_targetScalar e he) ht
  triple := ht

/-- Passage from an actual tensor comparison to the coaction respects every degree. -/
theorem actualAffineCechDatumOfFramedComparison_coaction
    (G : ℕ → Submodule S A)
    (hG : ∀ d x, e x ∈ (G d).baseChange Pair₂ ↔ x ∈ (G d).baseChange Pair)
    (d : ℕ) ⦃x : A⦄ (hx : x ∈ G d) :
    (actualAffineCechDatumOfFramedComparison e he ht).toDescent.coaction x ∈
      ((G d).restrictScalars R).baseChange S := by
  apply (normalizedOverlapTransition_mem_baseChange e (G d) (hG d) ((1 : S) ⊗ₜ[R] x)).mpr
  exact Submodule.tmul_mem_baseChange_of_mem 1 (show x ∈ (G d).restrictScalars R from hx)

end WP.AlgebraicGeometry.AffineDescent.AffineCech

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

local notation "LeftPair" => S ⊗[R] S
local notation "RightPair" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "l" => pullback.fst u u
local notation "r" => pullback.snd u u
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A
local notation "sections" => actualStableLogarithmicSectionAlgebra_arbitraryBase F A

local instance recoveryScalar : Algebra R sections :=
  ((algebraMap S sections).comp (algebraMap R S)).toAlgebra
local instance recoveryTower : IsScalarTower R S sections :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (cartesianStableFamily F
      (affineOverlapLeft R S)))
    (C : ActualStableLogarithmicFiniteFramesArbitraryBase (cartesianStableFamily F
      (affineOverlapRight R S)))

local notation "pairDatum" => actualStableLogarithmicFramedPair F A a B C

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2300000 in
-- The original graded recovery gets both of its actual Cartesian legs from the chosen frames.
/-- When the normalized tensor cocycle holds, the recovered family realizes the original
marked action on the full scheme-theoretic overlap, for arbitrary affine coefficient rings. -/
theorem exists_actualStableLogarithmicFramedPair_recovery [LocallyOfFinitePresentation u]
    (qR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℚ))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A)
    (ht : ∀ z : S ⊗[R] (S ⊗[R] sections),
      let θ := normalizedOverlapTransition (pairDatum).map
      let L := Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z)) :
    ∃ (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
      (b : F ≅ cartesianStableFamily H u),
      (cartesianStableFamilyFunctor l).mapIso b ≪≫ stableMarkedCartesianCechTransition u H =
        a ≪≫ (cartesianStableFamilyFunctor r).mapIso b := by
  let E := pairDatum
  let D := actualAffineCechDatumOfFramedComparison E.map E.commutes ht
  let hd := actualAffineCechDatumOfFramedComparison_coaction E.map E.commutes ht grade E.grade
  let c := (affineOverlap_isPullback R S).isoPullback
  have hl : c.hom ≫ l = affineOverlapLeft R S :=
    (affineOverlap_isPullback R S).isoPullback_hom_fst
  have hr : c.hom ≫ r = affineOverlapRight R S :=
    (affineOverlap_isPullback R S).isoPullback_hom_snd
  obtain ⟨H, _, b, _, hb⟩ := exists_original_stableMarkedFamily_of_gradedCechRecovery
    D grade hd qR F a
    (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A h)
    (actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F A h)
    E.map rfl E.commutes E.grade
    (actualStableLogarithmicFramedLeg (K := LeftPair) F A h B l c hl)
    (actualStableLogarithmicFramedLeg (K := RightPair) F A h C r c hr)
    (actualStableLogarithmicFramedLeg_toSource (K := LeftPair) F A h B l c hl)
    (actualStableLogarithmicFramedLeg_toSource (K := RightPair) F A h C r c hr)
    (actualStableLogarithmicFramedPair_original F A h a B C)
  exact ⟨H, b, hb⟩

end WP.AlgebraicGeometry.MarkedCurves

end
