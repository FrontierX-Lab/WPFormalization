import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsResidueLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCover
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechFaithfullyFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPositiveMap
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.FieldTheory.AlgebraicClosure

/-! Positive finite ordered Čech cohomology gives the actual prime-local
section lifts used to construct an affine positive cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {a : ℕ}
  (q : X ⟶ Spec (CommRingCat.of R))
  (O : Fin a → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev Z := Spec (CommRingCat.of R)
private abbrev A (z : Z (R := R)) := Localization.AtPrime z.asIdeal
private abbrev K (z : Z (R := R)) := z.asIdeal.ResidueField
private abbrev baseLocalization (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (A z)))
private abbrev locFirst (z : Z (R := R)) := pullback.fst q (baseLocalization z)
private abbrev locSecond (z : Z (R := R)) := pullback.snd q (baseLocalization z)
private abbrev locFibre (z : Z (R := R)) := actualAffineFibreToPrimeLocalization q z
private abbrev resSecond (z : Z (R := R)) :=
  q.fiberToSpecResidueField z ≫ Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv
private abbrev locOpen (z : Z (R := R)) (i : Fin a) := locFirst q z ⁻¹ᵁ O i
private abbrev locModule (z : Z (R := R)) := (Scheme.Modules.pullback (locFirst q z)).obj M
private abbrev locFrame (hO : iSup O = ⊤) (z : Z (R := R)) :=
  actualRankOneFrame_pullback O F (locFirst q z) (Iso.refl (locModule (M := M) q z)) hO
private abbrev baseCoeff (i j : Fin a) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev locCoeff (hO : iSup O = ⊤) (z : Z (R := R)) (i j : Fin a) :
    Γ(pullback q (baseLocalization z), locOpen q O z i ⊓ locOpen q O z j) :=
  actualOpenFrameTransition (locOpen q O z) (locFrame q O F hO z) i j
private abbrev locOriginalCoeff (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (locFirst q z)
private abbrev resCoeff (hO : iSup O = ⊤) (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (locOpen q O z) (locCoeff q O F hO z) (locFibre q z)
private abbrev resOpen (z : Z (R := R)) (i : Fin a) := locFibre q z ⁻¹ᵁ locOpen q O z i
private abbrev fibreCoeff (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (q.fiberι z)
private abbrev fibreOpen (z : Z (R := R)) (i : Fin a) := q.fiberι z ⁻¹ᵁ O i
private abbrev fibreSection (z : Z (R := R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fibreOpen q O z) (fibreCoeff q O F z) d
private abbrev fibreNonvanishing (z : Z (R := R)) {d : ℕ} (s : fibreSection q O F z d) :=
  actualZariskiLinePowerSections_nonvanishing (fibreOpen q O z) (fibreCoeff q O F z) s

/-- The actual ordered Čech complex of a powered line on the pullback to
the local ring of an original base prime. -/
abbrev actualRankOnePrimeLocalOrderedCech (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (locSecond q z)).obj
    (actualZariskiGluedLine (locOpen q O z) (fun i j => locCoeff q O F hO z i j ^ d)))
    (locOpen q O z)

/-- The residue-side Čech complex of the inherited power frames lives on
the original scheme-theoretic fibre. -/
abbrev actualRankOnePrimeResidueOrderedCech (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (resSecond q z)).obj
    (actualZariskiGluedLine (resOpen q O z) (fun i j => resCoeff q O F hO z i j ^ d)))
    (resOpen q O z)

/-- Positive cohomology of the actual localized power complex is finite
over the original local ring. -/
abbrev actualRankOnePrimeLocalOrderedCech_positiveFinite
    (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) :=
  let C := actualRankOnePrimeLocalOrderedCech q O F hO z d
  ∀ n, Module.Finite (A z)
    ((LinearMap.ker (C.d (n + 1) (n + 2)).hom) ⧸
      LinearMap.range (actualCechDifferentialToCycles C n))

variable [IsProper q] [Flat q]

omit [Flat q] in
private theorem localSeparated (z : Z (R := R)) : (pullback q (baseLocalization z)).IsSeparated :=
  ⟨by
    let p := locSecond q z
    rw [← terminal.comp_from p]
    infer_instance⟩

omit [IsProper q] [Flat q] in
private theorem localOpen_affine (z : Z (R := R)) (hAff : ∀ i, IsAffineOpen (O i)) :
    ∀ i, IsAffineOpen (locOpen q O z i) := by
  let : IsAffineHom (locFirst q z) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback q (baseLocalization z)).flip (by infer_instance)
  exact fun i => (hAff i).preimage (locFirst q z)

set_option maxHeartbeats 750000 in
-- Affineness and flatness are inherited by the actual prime pullback.
/-- Finiteness in positive degrees on the true local ring and exactness
on its true residue fibre give a lift of the nonvanishing open of any
original section on the fibre. -/
theorem actualRankOnePowerSections_primeLocalFibreLift_of_orderedCech
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (z : Z (R := R)) (d : ℕ)
    (hFin : actualRankOnePrimeLocalOrderedCech_positiveFinite q O F hO z d)
    (hEx : actualOrderedCechPositiveExact (actualRankOnePrimeResidueOrderedCech q O F hO z d))
    (s : fibreSection q O F z d) :
    ∃ t : actualZariskiLinePowerSections (locOpen q O z) (locOriginalCoeff q O F z) d,
      locFibre q z ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing
        (locOpen q O z) (locOriginalCoeff q O F z) t = fibreNonvanishing q O F z s := by
  let f := locFirst q z
  let g := locFibre q z
  let W := locOpen q O z
  let E := locFrame q O F hO z
  let := localSeparated q z
  have hW : iSup W = ⊤ := f.iSup_preimage_eq_top hO
  have hA := localOpen_affine q O z hAff
  have hLift := actualRankOnePowerSections_residueLift_of_orderedCech
    (actualAffineFibreToPrimeLocalization_isPullback q z) W E d hW hA hFin hEx
  have hComp : g ≫ f = q.fiberι z := actualAffineFibreToPrimeLocalization_fst q z
  obtain ⟨t, ht⟩ := actualRankOnePowerSections_nonvanishing_of_intermediateLift
    O F W E (Iso.refl (locModule (M := M) q z)) hComp hO hW hLift s
  have hFrame : locCoeff q O F hO z = locOriginalCoeff q O F z :=
    actualRankOneFrame_pullback_transition O F f (Iso.refl (locModule (M := M) q z)) hO
  obtain ⟨a₀, ha₀⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq W hFrame t
  exact ⟨a₀, by rw [ha₀]; exact ht⟩

/-- The actual fibre sections that generate and separate, together with
the finite positive Čech criterion, give a genuine affine positive cover. -/
theorem actualRankOneSectionProj_affinePositiveCover_of_primeFibreOrderedCech
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (m : Z (R := R) → ℕ)
    (hFin : ∀ z d, m z ≤ d → actualRankOnePrimeLocalOrderedCech_positiveFinite q O F hO z d)
    (hEx : ∀ z d, m z ≤ d →
      actualOrderedCechPositiveExact (actualRankOnePrimeResidueOrderedCech q O F hO z d))
    (hGen : ∀ z (x : q.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : fibreSection q O F z d), x ∈ fibreNonvanishing q O F z s)
    (hSep : ∀ z (x y : q.fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : fibreSection q O F z d),
        ¬ (x ∈ fibreNonvanishing q O F z s ↔ y ∈ fibreNonvanishing q O F z s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (baseCoeff O F) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s :=
  actualRankOneSectionProj_affinePositiveCover_of_primeLocalFibreSections q O F hO m
    (fun z d h s => actualRankOnePowerSections_primeLocalFibreLift_of_orderedCech
      q O F hO hAff z d (hFin z d h) (hEx z d h) s) hGen hSep

set_option maxHeartbeats 950000 in
-- Specialization compares the original local ring residue field with the scheme fibre.
/-- A perfect model of the actual prime-local line power complex gives
finite positive cohomology when its actual residue complex is positively exact. -/
theorem actualRankOnePrimeLocalOrderedCech_positiveFinite_of_finiteProjectiveModel
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (z : Z (R := R)) (d : ℕ)
    {P : CochainComplex (ModuleCat.{0} (A z)) ℤ}
    (model : P ⟶ (actualRankOnePrimeLocalOrderedCech q O F hO z d).extend
      ComplexShape.embeddingUpNat) [QuasiIso model]
    (b : ℕ) (hBound : ∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (P.X n))
    (hFinite : ∀ n, Module.Finite (A z) (P.X n))
    (hProjective : ∀ n, Module.Projective (A z) (P.X n))
    (hEx : actualOrderedCechPositiveExact (actualRankOnePrimeResidueOrderedCech q O F hO z d)) :
    actualRankOnePrimeLocalOrderedCech_positiveFinite q O F hO z d := by
  let := localSeparated q z
  have hW := (locFirst q z).iSup_preimage_eq_top hO
  have hAff' := localOpen_affine q O z hAff
  exact actualRankOnePowerSections_orderedCech_positiveFinite_of_finiteProjectiveModel
    (actualAffineFibreToPrimeLocalization_isPullback q z) (locOpen q O z) (locFrame q O F hO z)
    d hW hAff' model b hBound hFinite hProjective hEx

/-- On an Artinian affine ground, actual positive residue exactness
already supplies the finiteness needed for prime-local section lifting. -/
theorem actualRankOnePrimeLocalOrderedCech_positiveFinite_of_artinian
    [IsArtinianRing R] (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (z : Z (R := R)) (d : ℕ)
    (hEx : actualOrderedCechPositiveExact (actualRankOnePrimeResidueOrderedCech q O F hO z d)) :
    actualRankOnePrimeLocalOrderedCech_positiveFinite q O F hO z d := by
  let : IsArtinianRing (A z) := IsArtinianRing.localization_artinian z.asIdeal.primeCompl _
  let := localSeparated q z
  have hNil := (isArtinianRing_iff_isNilpotent_maximalIdeal (A z)).mp inferInstance
  have hW := (locFirst q z).iSup_preimage_eq_top hO
  have hAff' := localOpen_affine q O z hAff
  intro j
  have h := actualRankOnePowerSections_orderedCech_positiveSubsingleton_of_nilpotent
    (actualAffineFibreToPrimeLocalization_isPullback q z) (locOpen q O z) (locFrame q O F hO z)
    hNil d hW hAff' hEx j
  refine ⟨⟨∅, Submodule.eq_top_iff'.mpr (fun x => ?_)⟩⟩
  rw [h.elim x 0]
  exact Submodule.zero_mem _

private abbrev resPowerModule (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) :=
  actualZariskiGluedLine (resOpen q O z) (fun i j => resCoeff q O F hO z i j ^ d)

private abbrev closureMap (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (K z) (AlgebraicClosure (K z))))
private abbrev closureFirst (z : Z (R := R)) := pullback.fst (resSecond q z) (closureMap z)
private abbrev closureSecond (z : Z (R := R)) := pullback.snd (resSecond q z) (closureMap z)

/-- The geometric ordered complex is on the actual algebraic-closure
extension of the original scheme-theoretic fibre and its original power line. -/
abbrev actualRankOnePrimeGeometricOrderedCech (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (closureSecond q z)).obj
    ((Scheme.Modules.pullback (closureFirst q z)).obj (resPowerModule q O F hO z d)))
    (fun i => closureFirst q z ⁻¹ᵁ resOpen q O z i)

omit [Flat q] in
/-- Positive exactness may be proved on the actual geometric fibre and
descends to the original residue scheme, on the original affine frame complex. -/
theorem actualRankOnePrimeResidueOrderedCech_positiveExact_of_algebraicClosure
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (z : Z (R := R)) (d : ℕ)
    (hEx : actualOrderedCechPositiveExact (actualRankOnePrimeGeometricOrderedCech q O F hO z d)) :
    actualOrderedCechPositiveExact (actualRankOnePrimeResidueOrderedCech q O F hO z d) := by
  let g := locFibre q z
  let p := resSecond q z
  let H := actualAffineFibreToPrimeLocalization_isPullback q z
  let W := locOpen q O z
  let E := locFrame q O F hO z
  let V := resOpen q O z
  let L := (Scheme.Modules.pullback g).obj (locModule (M := M) q z)
  have hW : iSup W = ⊤ := (locFirst q z).iSup_preimage_eq_top hO
  have hV : iSup V = ⊤ := g.iSup_preimage_eq_top hW
  let D := actualRankOneFrame_pullback W E g (Iso.refl L) hW
  let : IsAffineHom g :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  let : (q.fiber z).IsSeparated := ⟨by
    rw [← terminal.comp_from p]
    infer_instance⟩
  have hD : (fun i j => (actualOpenFrameTransition V D i j : Γ(q.fiber z, V i ⊓ V j))) =
      resCoeff q O F hO z :=
    actualRankOneFrame_pullback_transition W E g (Iso.refl L) hW
  let M₀ := resPowerModule q O F hO z d
  let : M₀.IsLocallyFree := by
    change (actualZariskiGluedLine V (fun i j => resCoeff q O F hO z i j ^ d)).IsLocallyFree
    rw [← hD]
    exact actualZariskiLinePower_locallyFree V D hV d
  let Y := pullback p (closureMap z)
  let M₁ : Y.Modules := (Scheme.Modules.pullback (closureFirst q z)).obj M₀
  exact actualGroundOrderedCechPositiveExact_of_faithfullyFlat
    (IsPullback.of_hasPullback p (closureMap z)) V M₀ M₁ (𝟙 M₁)
    (fun i => (localOpen_affine q O z hAff i).preimage g) hEx

/-- The actual algebraic-closure extension of the original residue curve. -/
abbrev actualRankOnePrimeGeometricCurve (z : Z (R := R)) :=
  pullback (resSecond q z) (closureMap z)

/-- The total projection from the actual algebraic-closure extension
of the original scheme-theoretic residue fibre. -/
abbrev actualRankOnePrimeGeometricFirst (z : Z (R := R)) :=
  closureFirst q z ≫ q.fiberι z

/-- The structure morphism of that exact algebraic-closure extension. -/
abbrev actualRankOnePrimeGeometricGround (z : Z (R := R)) :=
  closureSecond q z

/-- The genuine geometric point of the original affine base. -/
abbrev actualRankOnePrimeGeometricBase (z : Z (R := R)) :=
  closureMap z ≫ Spec.map (CommRingCat.ofHom (algebraMap (A z) (K z))) ≫ baseLocalization z

omit [IsProper q] [Flat q] in
/-- The actual recorded geometric curve is the Cartesian fibre at
the original geometric point of the base. -/
theorem actualRankOnePrimeGeometric_isPullback (z : Z (R := R)) :
    IsPullback (actualRankOnePrimeGeometricFirst q z) (actualRankOnePrimeGeometricGround q z)
      q (actualRankOnePrimeGeometricBase z) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap (A z) (K z)))
  have hr : IsPullback (q.fiberι z) (resSecond q z) q (a ≫ baseLocalization z) := by
    rw [← actualAffineFibreToPrimeLocalization_fst q z]
    exact (actualAffineFibreToPrimeLocalization_isPullback q z).paste_horiz
      (IsPullback.of_hasPullback q (baseLocalization z))
  exact (IsPullback.of_hasPullback (resSecond q z) (closureMap z)).paste_horiz hr

private abbrev directGeomOpen (z : Z (R := R)) (i : Fin a) :=
  actualRankOnePrimeGeometricFirst q z ⁻¹ᵁ O i

set_option maxHeartbeats 2600000 in
-- Compare the original residue powers through the genuine prime-local and geometric pullbacks.
omit [IsProper q] [Flat q] in
/-- Positive exactness in the literal inherited frames on the actual
geometric power line gives positive exactness of the recorded prime
geometric Čech complex. -/
theorem actualRankOnePrimeGeometricOrderedCech_positiveExact_of_originalFrames
    (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ)
    {N : (pullback (resSecond q z) (closureMap z)).Modules}
    (b : (Scheme.Modules.pullback (actualRankOnePrimeGeometricFirst q z)).obj M ≅ N)
    (hEx : let D := actualRankOneFrame_pullback O F
                (actualRankOnePrimeGeometricFirst q z) b hO
           actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
             ((affineGroundModuleSheafFunctor (closureSecond q z)).obj
               (actualZariskiGluedLine (directGeomOpen q O z)
                 (fun i j => (actualOpenFrameTransition (directGeomOpen q O z) D i j) ^ d)))
             (directGeomOpen q O z))) :
    actualOrderedCechPositiveExact (actualRankOnePrimeGeometricOrderedCech q O F hO z d) := by
  let j := locFirst q z
  let g := locFibre q z
  let h := closureFirst q z
  let p := actualRankOnePrimeGeometricFirst q z
  let Q := actualZariskiGluedLine O (fun i k => baseCoeff O F i k ^ d)
  have hComp : g ≫ j = q.fiberι z := actualAffineFibreToPrimeLocalization_fst q z
  have hLoc : locCoeff q O F hO z = locOriginalCoeff q O F z :=
    actualRankOneFrame_pullback_transition O F j (Iso.refl (locModule (M := M) q z)) hO
  have hRes : resCoeff q O F hO z =
      actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (g ≫ j) := by
    unfold resCoeff
    rw [hLoc]
    rfl
  let A := (Scheme.Modules.pullbackCongr hComp).app Q
  let E₁ : resPowerModule q O F hO z d ≅ (Scheme.Modules.pullback (q.fiberι z)).obj Q :=
    eqToIso (congrArg (fun u => actualZariskiGluedLine (resOpen q O z) (fun i k => u i k ^ d))
      hRes) ≪≫ (actualZariskiLinePower_pullbackIso O F (g ≫ j) hO d).symm ≪≫ A
  let D := actualRankOneFrame_pullback O F p b hO
  have hD : (fun i k => (actualOpenFrameTransition (directGeomOpen q O z) D i k :
      Γ(pullback (resSecond q z) (closureMap z),
        directGeomOpen q O z i ⊓ directGeomOpen q O z k))) =
      actualZariskiGluedLine_restrictTransition O (baseCoeff O F) p :=
    actualRankOneFrame_pullback_transition O F p b hO
  let E := (Scheme.Modules.pullback h).mapIso E₁ ≪≫
    (Scheme.Modules.pullbackComp h (q.fiberι z)).app Q ≪≫
    actualZariskiLinePower_pullbackIso O F p hO d ≪≫
    eqToIso (congrArg (fun u => actualZariskiGluedLine (directGeomOpen q O z)
      (fun i k => u i k ^ d)) hD.symm)
  have hOp : (fun i => h ⁻¹ᵁ resOpen q O z i) = directGeomOpen q O z := by
    funext i
    change h ⁻¹ᵁ ((g ≫ j) ⁻¹ᵁ O i) = h ⁻¹ᵁ ((q.fiberι z) ⁻¹ᵁ O i)
    rw [hComp]
  unfold actualRankOnePrimeGeometricOrderedCech
  rw [hOp]
  let E₀ := (affineGroundModuleSheafFunctor (closureSecond q z)).mapIso E
  apply actualOrderedCechPositiveExact_of_positiveBijective E₀.inv (directGeomOpen q O z) _ hEx
  intro n s
  have : IsIso E₀.inv.hom := (sheafToPresheaf _ _).map_isIso E₀.inv
  exact ConcreteCategory.bijective_of_isIso (E₀.inv.hom.app _)

end WP.AlgebraicGeometry.MarkedCurves
