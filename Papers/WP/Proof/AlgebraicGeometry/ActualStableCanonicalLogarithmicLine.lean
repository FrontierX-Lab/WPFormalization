import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFamilyIsoScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFamilyIsoComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasScalarComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedScalarPullbackComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleAtlasBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicLine

/-! The actual canonical line glued from the original affine presentations
can be twisted by the effective divisor of the same marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.prestable.curve

omit [IsLocallyNoetherian (Spec (CommRingCat.of R))] in
private theorem totalSeparated : (X F).IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

private def canonicalFrames (x : X F) :
    ActualRelativeCanonicalModuleFrame F.prestable.projection x := by
  let := F.prestable.proper
  let := F.prestable.flat
  let := F.prestable.lfp
  exact actualRelativeCanonicalModuleFrameChoice F.prestable.projection
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) x

/-- The actual affine canonical coefficient modules glued on the original total curve. -/
def actualStableCanonicalModuleLine : (X F).Modules := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine (canonicalFrames F)

/-- The glued line has the unit frame of the corresponding original affine cover. -/
theorem actualStableCanonicalModuleLine_rankOneFrames (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((actualStableCanonicalModuleLine F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let := totalSeparated F
  let A := canonicalFrames F
  exact ⟨(A x).originalOpen, (A x).originalOpen_mem, ⟨actualCanonicalModuleAtlasLine_frame A x⟩⟩

/-- The glued original canonical line is locally free. -/
theorem actualStableCanonicalModuleLine_locallyFree :
    (actualStableCanonicalModuleLine F).IsLocallyFree := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine_locallyFree (canonicalFrames F)

/-- The logarithmic twist of the glued line by all original ordered marks. -/
def actualStableCanonicalLogarithmicLine : (X F).Modules :=
  actualStableMarkedLogarithmicTwist F (actualStableCanonicalModuleLine F)

/-- The original logarithmic twist retains a rank-one frame near every point. -/
theorem actualStableCanonicalLogarithmicLine_rankOneFrames (x : X F) :
    ∃ U : (X F).Opens, x ∈ U ∧ Nonempty
      ((actualStableCanonicalLogarithmicLine F).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  actualStableMarkedLogarithmicTwist_rankOneFrames F (actualStableCanonicalModuleLine F)
    (actualStableCanonicalModuleLine_rankOneFrames F) x

/-- The original logarithmic twist is a locally free module on the same curve. -/
theorem actualStableCanonicalLogarithmicLine_locallyFree :
    (actualStableCanonicalLogarithmicLine F).IsLocallyFree :=
  actualStableMarkedLogarithmicTwist_rankOneLocallyFree F (actualStableCanonicalModuleLine F)
    (actualStableCanonicalModuleLine_rankOneFrames F)


section ScalarChange

variable (S : Type) [CommRing S] [Algebra R S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]

private abbrev scalarMap := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev changedFamily := cartesianStableFamily F (scalarMap (R := R) S)
private abbrev sourceProjection := pullback.fst F.prestable.projection (scalarMap (R := R) S)

private def actualStableCanonicalModuleLine_scalarChangeIso :
    (Scheme.Modules.pullback (sourceProjection F S)).obj (actualStableCanonicalModuleLine F) ≅
      actualStableCanonicalModuleLine (changedFamily F S) := by
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (canonicalFrames F) (canonicalFrames (changedFamily F S))

end ScalarChange

variable {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

/-- The actual canonical line of the original stable marked curve commutes
with every map of affine locally Noetherian bases. -/
def actualStableCanonicalModuleLine_baseChangeIso :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
        (actualStableCanonicalModuleLine F) ≅
      actualStableCanonicalModuleLine (cartesianStableFamily F f) := by
  letI := actualAffineMapAlgebra f
  rw [← actualAffineMapAlgebra_SpecMap f]
  exact actualStableCanonicalModuleLine_scalarChangeIso F S

/-- After changing the original affine locally Noetherian base the
logarithmic twist is the original canonical line twisted by the changed marks. -/
def actualStableCanonicalLogarithmicLine_baseChangeIso :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj
        (actualStableCanonicalLogarithmicLine F) ≅
      actualStableCanonicalLogarithmicLine (cartesianStableFamily F f) :=
  actualStableMarkedLogarithmicTwist_baseChangeIso F f (actualStableCanonicalModuleLine F) ≪≫
    WP.Geometry.ModuleHomSheaf.Pullback.homIso (cartesianStableFamily F f).prestable.curve
      (Iso.refl _) (actualStableCanonicalModuleLine_baseChangeIso F f)

section FamilyIso

variable {H F₀ : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (a : MarkedFamilyIso H.prestable.projection F₀.prestable.projection
    H.prestable.marks F₀.prestable.marks)

/-- An exact isomorphism of original stable families preserves their
actual canonical lines. -/
def actualStableCanonicalModuleLine_familyIso :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableCanonicalModuleLine F₀) ≅
      actualStableCanonicalModuleLine H := by
  let := totalSeparated F₀
  let := totalSeparated H
  exact actualCanonicalModuleAtlasLine_familyIso a.iso a.hom_over
    (canonicalFrames F₀) (canonicalFrames H)

/-- The isomorphism of original stable families also preserves the
actual logarithmic line with the ordered marking divisor. -/
def actualStableCanonicalLogarithmicLine_familyIso :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableCanonicalLogarithmicLine F₀) ≅
      actualStableCanonicalLogarithmicLine H :=
  actualStableMarkedLogarithmicTwist_familyIso a
    (actualStableCanonicalModuleLine F₀) (actualStableCanonicalModuleLine H)
    (actualStableCanonicalModuleLine_familyIso a)

end FamilyIso

section ScalarComposition

variable (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of T))]

private theorem actualStableCanonicalModuleLine_baseChangeIso_scalarMap :
    actualStableCanonicalModuleLine_baseChangeIso F (scalarMap (R := R) S) =
      actualStableCanonicalModuleLine_scalarChangeIso F S := by
  have hA : actualAffineMapAlgebra (scalarMap (R := R) S) = ‹Algebra R S› := by
    unfold actualAffineMapAlgebra scalarMap
    rw [Spec.preimage_map]
    exact toAlgebra_algebraMap
  have hScalar (A A' : Algebra R S) (h : A = A') :
      HEq (letI := A; actualStableCanonicalModuleLine_scalarChangeIso F S)
        (letI := A'; actualStableCanonicalModuleLine_scalarChangeIso F S) := by
    cases h
    rfl
  unfold actualStableCanonicalModuleLine_baseChangeIso
  rw [eq_mpr_eq_cast]
  exact eq_of_heq ((cast_heq _ _).trans (hScalar _ _ hA))

/-- On the original stable marked families, two canonical scalar
comparisons equal the comparison along the composite, transported
by its actual marked associator. -/
theorem actualStableCanonicalModuleLine_baseChangeIso_comp :
    let f := scalarMap (R := R) S
    let u := scalarMap (R := S) T
    let v := scalarMap (R := R) T
    let F₁ := cartesianStableFamily F f
    let F₂ := cartesianStableFamily F₁ u
    let D := cartesianStableFamily F v
    let a : MarkedFamilyIso F₂.prestable.projection D.prestable.projection
      F₂.prestable.marks D.prestable.marks :=
      actualMarkedScalarPullbackCompIso (S := S) (T := T) F.prestable.projection
        F.prestable.marks F.prestable.section_eq
    (actualCanonicalModuleAtlasScalarCompositionPullback (S := S) (T := T)
      F.prestable.projection).app (actualStableCanonicalModuleLine F) ≪≫
        (Scheme.Modules.pullback (pullback.fst F₁.prestable.projection u)).mapIso
          (actualStableCanonicalModuleLine_baseChangeIso F f) ≪≫
        actualStableCanonicalModuleLine_baseChangeIso F₁ u =
    (Scheme.Modules.pullback a.iso.hom).mapIso
      (actualStableCanonicalModuleLine_baseChangeIso F v) ≪≫
      actualStableCanonicalModuleLine_familyIso a := by
  intro f u v F₁ F₂ D a
  change _ ≪≫ (Scheme.Modules.pullback (sourceProjection F₁ T)).mapIso
      (actualStableCanonicalModuleLine_baseChangeIso F (scalarMap (R := R) S)) ≪≫
      actualStableCanonicalModuleLine_baseChangeIso F₁ (scalarMap (R := S) T) =
    (Scheme.Modules.pullback a.iso.hom).mapIso
      (actualStableCanonicalModuleLine_baseChangeIso F (scalarMap (R := R) T)) ≪≫
      actualStableCanonicalModuleLine_familyIso a
  rw [actualStableCanonicalModuleLine_baseChangeIso_scalarMap F S,
    actualStableCanonicalModuleLine_baseChangeIso_scalarMap F₁ T,
    actualStableCanonicalModuleLine_baseChangeIso_scalarMap F T]
  let := totalSeparated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso_comp
    (canonicalFrames F) (canonicalFrames F₁) (canonicalFrames D) (canonicalFrames F₂)

end ScalarComposition


section FamilyComposition

variable {F₀ H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (a : MarkedFamilyIso H.prestable.projection F₀.prestable.projection
    H.prestable.marks F₀.prestable.marks)
  (b : MarkedFamilyIso J.prestable.projection H.prestable.projection
    J.prestable.marks H.prestable.marks)

/-- The actual canonical line comparisons for exact original marked
families compose under their actual relative isomorphisms. -/
theorem actualStableCanonicalModuleLine_familyIso_comp :
    (Scheme.Modules.pullback b.iso.hom).mapIso (actualStableCanonicalModuleLine_familyIso a) ≪≫
      actualStableCanonicalModuleLine_familyIso b =
    (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app
        (actualStableCanonicalModuleLine F₀) ≪≫
      actualStableCanonicalModuleLine_familyIso (b.trans a) := by
  let := totalSeparated F₀
  let := totalSeparated H
  let := totalSeparated J
  unfold actualStableCanonicalModuleLine_familyIso
  exact actualCanonicalModuleAtlasLine_familyIso_comp_anyChoice a.iso a.hom_over
    b.iso b.hom_over (canonicalFrames F₀) (canonicalFrames H) (canonicalFrames J)

end FamilyComposition

section FamilyIsoScalarChange

open WP.Geometry.ModuleHomSheaf.Pullback

variable {H E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  {K : Type} [CommRing K] [IsLocallyNoetherian (Spec (CommRingCat.of K))]
  (k : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev changedH := cartesianStableFamily H k
private abbrev changedE := cartesianStableFamily E k
private abbrev pH := pullback.fst H.prestable.projection k
private abbrev pE := pullback.fst E.prestable.projection k

variable
  (a : MarkedFamilyIso H.prestable.projection E.prestable.projection
    H.prestable.marks E.prestable.marks)
  (a' : MarkedFamilyIso (changedH (H := H) k).prestable.projection
    (changedE (E := E) k).prestable.projection
    (changedH (H := H) k).prestable.marks (changedE (E := E) k).prestable.marks)
  (ha : a'.iso.hom ≫ pE (E := E) k = pH (H := H) k ≫ a.iso.hom)

set_option maxHeartbeats 700000 in
-- The selected stable frames are the actual original canonical charts on all four schemes.
/-- The actual canonical stable line comparisons respect the Cartesian
square of an exact marked-family isomorphism over the affine base. -/
theorem actualStableCanonicalModuleLine_familyIso_baseChange :
    (inverseImagePathIso a.iso.hom (pH (H := H) k) (pE (E := E) k) a'.iso.hom ha).app
        (actualStableCanonicalModuleLine E) ≪≫
      (Scheme.Modules.pullback (pH (H := H) k)).mapIso
        (actualStableCanonicalModuleLine_familyIso a) ≪≫
        actualStableCanonicalModuleLine_baseChangeIso H k =
    (Scheme.Modules.pullback a'.iso.hom).mapIso
      (actualStableCanonicalModuleLine_baseChangeIso E k) ≪≫
      actualStableCanonicalModuleLine_familyIso a' := by
  let := actualAffineMapAlgebra k
  revert a' ha
  rw [← actualAffineMapAlgebra_SpecMap k]
  intro a' ha
  rw [actualStableCanonicalModuleLine_baseChangeIso_scalarMap H K,
    actualStableCanonicalModuleLine_baseChangeIso_scalarMap E K]
  let := totalSeparated E
  let := totalSeparated H
  exact actualCanonicalModuleAtlasLine_familyIso_baseChange (S := K)
    a.iso a.hom_over a'.iso a'.hom_over ha (canonicalFrames E) (canonicalFrames H)
    (canonicalFrames (changedFamily E K)) (canonicalFrames (changedFamily H K))

end FamilyIsoScalarChange

end WP.AlgebraicGeometry.MarkedCurves
