import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedStability

/-! Any actual choice of section pulls back the original universal marked
curve and its contraction to the original unpointed family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0) (s : T ⟶ F.prestable.curve)

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev q' := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance originalSectionPullbackProper : IsProper (p F) := F.prestable.proper

local instance originalSectionPullbackCurveNoetherian : IsLocallyNoetherian F.prestable.curve :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)

local instance originalSectionPullbackProductNoetherian :
    IsLocallyNoetherian (pullback (p F) (p F)) := LocallyOfFiniteType.isLocallyNoetherian (q F)

local instance originalSectionPullbackCurveSeparated : F.prestable.curve.IsSeparated := by
  constructor
  have hSep : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at hSep

local instance originalSectionPullbackProductSeparated : (pullback (p F) (p F)).IsSeparated := by
  constructor
  have hSep : IsSeparated ((q F ≫ p F) ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at hSep

/-- This is the literal Cartesian expansion along the chosen original point. -/
def actualMarkedFamilyOfUniversalSection : StableMarkedCurveFamily T g 1 :=
  cartesianStableFamily (stableUnpointedUniversalStableMarkedFamily F) s

/-- The contracted chosen family is the same Cartesian pullback of the original
unpointed universal curve over its original point space. -/
def actualPullbackUniversalSectionContraction :
    (actualMarkedFamilyOfUniversalSection F s).prestable.curve ⟶ pullback (q F) s :=
  actualContractionBaseChange (c F) (q F) s

@[reassoc, simp]
theorem actualPullbackUniversalSectionContraction_fst :
    actualPullbackUniversalSectionContraction F s ≫ pullback.fst (q F) s =
      pullback.fst (q' F) s ≫ c F := actualContractionBaseChange_fst (c F) (q F) s

@[reassoc, simp]
theorem actualPullbackUniversalSectionContraction_snd :
    actualPullbackUniversalSectionContraction F s ≫ pullback.snd (q F) s =
      (actualMarkedFamilyOfUniversalSection F s).prestable.projection :=
  actualContractionBaseChange_snd (c F) (q F) s

/-- The square uses the original expansion and contraction simultaneously. -/
theorem actualPullbackUniversalSectionContraction_isPullback :
    IsPullback (pullback.fst (q' F) s) (actualPullbackUniversalSectionContraction F s)
      (c F) (pullback.fst (q F) s) :=
  actualContractionBaseChange_isPullback (c F) (q F) s

/-- Properness, surjectivity and connected geometric fibres hold after any
base change along a genuine point of the original unpointed family. -/
theorem actualPullbackUniversalSectionContraction_geometry :
    IsProper (actualPullbackUniversalSectionContraction F s) ∧
    Surjective (actualPullbackUniversalSectionContraction F s) ∧
    GeometricallyConnected (actualPullbackUniversalSectionContraction F s) := by
  have h := actualPullbackUniversalSectionContraction_isPullback F s
  refine ⟨MorphismProperty.of_isPullback (P := @IsProper) h ?_,
    MorphismProperty.of_isPullback (P := @Surjective) h
      (stableUnpointedUniversalMarkedContraction_surjective F),
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) h
      (stableUnpointedUniversalMarkedContraction_geometricallyConnected F)⟩
  exact actualMarkedIdealDualRelativeProj_toBase_isProper (pullback.diagonal (p F))

/-- The arbitrary original contraction is a closed topological quotient. -/
theorem actualPullbackUniversalSectionContraction_isQuotientMap :
    IsQuotientMap (actualPullbackUniversalSectionContraction F s) := by
  obtain ⟨hProper,hSurj,_⟩ := actualPullbackUniversalSectionContraction_geometry F s
  let _ : IsProper (actualPullbackUniversalSectionContraction F s) := hProper
  let _ : Surjective (actualPullbackUniversalSectionContraction F s) := hSurj
  exact (actualPullbackUniversalSectionContraction F s).isClosedMap.isQuotientMap
    (actualPullbackUniversalSectionContraction F s).continuous
    (actualPullbackUniversalSectionContraction F s).surjective

/-- The original contraction after arbitrary base change identifies all
sections of its actual structure sheaf. -/
theorem actualPullbackUniversalSectionContraction_app_isIso
    (U : (pullback (q F) s).Opens) :
    IsIso ((actualPullbackUniversalSectionContraction F s).app U) := by
  let G := cartesianStableFamily F (p F)
  let _ : Flat (q F) := G.prestable.flat
  let _ : Surjective (actualIdealDualRelativeProj_toBase (pullback.diagonal (p F)).ker) :=
    stableUnpointedUniversalMarkedContraction_surjective F
  have hNodal : ∀ (L : Type) [Field L] (v : Spec (CommRingCat.of L) ⟶ F.prestable.curve),
      AtWorstNodal (pullback.snd (q F) v) := fun L _ v => (G.prestable.geometricFibres L v).nodal
  have H := actualNodalSectionProj_contraction_affineEtaleCover (q F) (pullback.diagonal (p F))
    (pullback.diagonal_snd (p F)) hNodal
  let _ : IsProper (actualPullbackUniversalSectionContraction F s) :=
    (actualPullbackUniversalSectionContraction_geometry F s).1
  apply actualContraction_app_isIso_of_acyclicCover
    (actualPullbackUniversalSectionContraction F s) _ U
  intro x
  exact exists_actualContractionAcyclicAffineOpen_at_relative
    (actualPullbackUniversalSectionContraction F s)
    (pullback.snd (q F) s) (actualContractionBaseChange_affineEtaleAcyclicCover s H) x

/-- The proper original contraction cancels morphisms of schemes after any base change. -/
theorem actualPullbackUniversalSectionContraction_epi :
    Epi (actualPullbackUniversalSectionContraction F s) :=
  actualContraction_epi_of_surjective_sections (actualPullbackUniversalSectionContraction F s)
    (actualPullbackUniversalSectionContraction_isQuotientMap F s).surjective
    (actualPullbackUniversalSectionContraction_app_isIso F s)

/-- Every actual morphism constant on the contraction fibres factors uniquely
through the original family on the same arbitrary base. -/
theorem actualPullbackUniversalSectionContraction_existsUnique_desc
    {Z : Scheme.{0}} (m : (actualMarkedFamilyOfUniversalSection F s).prestable.curve ⟶ Z)
    (hm : ∀ x y, actualPullbackUniversalSectionContraction F s x =
      actualPullbackUniversalSectionContraction F s y → m x = m y) :
    ∃! u : pullback (q F) s ⟶ Z, actualPullbackUniversalSectionContraction F s ≫ u = m := by
  let φ := actualPullbackUniversalSectionContraction F s
  let _ : Epi φ := actualPullbackUniversalSectionContraction_epi F s
  obtain ⟨u,hu⟩ := actualContraction_exists_morphism_desc φ
    (actualPullbackUniversalSectionContraction_isQuotientMap F s)
    (actualPullbackUniversalSectionContraction_app_isIso F s) m hm
  exact ⟨u,hu,fun v hv => (cancel_epi φ).mp (hv.trans hu.symm)⟩

/-- The unexpanded target carries the chosen section over the same base. -/
def actualPullbackUniversalOriginalSection : T ⟶ pullback (q F) s :=
  actualContractionBaseChangedMark (q F) (pullback.diagonal (p F))
    (pullback.diagonal_snd (p F)) s

/-- The expanded section maps to the actual unexpanded section. -/
theorem actualPullbackUniversalSectionContraction_mark :
    (actualMarkedFamilyOfUniversalSection F s).prestable.marks 0 ≫
      actualPullbackUniversalSectionContraction F s =
        actualPullbackUniversalOriginalSection F s := by
  let m := stableUnpointedUniversalCanonicalMark F
  have hm : (actualMarkedFamilyOfUniversalSection F s).prestable.marks 0 ≫
      pullback.fst (q' F) s = s ≫ m := by
    exact cartesianMarks_fst (q' F) s (fun _ : Fin 1 => m)
      (fun _ => stableUnpointedUniversalCanonicalMark_section F) 0
  have hmc : m ≫ c F = pullback.diagonal (p F) := stableUnpointedUniversalCanonicalMark_contracts F
  apply pullback.hom_ext
  · rw [Category.assoc, actualPullbackUniversalSectionContraction_fst F s,
      ← Category.assoc, hm, Category.assoc, hmc]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc, actualPullbackUniversalSectionContraction_snd,
      PointedPrestableFamily.section_eq, actualPullbackUniversalOriginalSection,
      actualContractionBaseChangedMark, pullback.lift_snd]

omit [IsLocallyNoetherian S] [S.IsSeparated] in
/-- In the arbitrary base change the closed support is exactly the actual
unexpanded marked section. -/
theorem actualPullbackUniversalOriginalSection_mem_support_iff (x : ↥(pullback (q F) s)) :
    pullback.fst (q F) s x ∈ ((pullback.diagonal (p F)).ker.support : Set _) ↔
      x ∈ Set.range (actualPullbackUniversalOriginalSection F s) :=
  actualContractionBaseChangedMark_mem_support_iff (q F) (pullback.diagonal (p F))
    (pullback.diagonal_snd (p F)) s x

/-- The entire complement of the pulled-back marked locus is unchanged. -/
theorem actualPullbackUniversalSectionContraction_off_mark_isIso :
    IsIso (actualPullbackUniversalSectionContraction F s ∣_
      (pullback.fst (q F) s ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker)) :=
  actualIdealDualContraction_baseComplement_isIso (pullback.diagonal (p F)).ker (q F) s

/-- Contracting on the original family over the composed base map uses the
actual comparison of two successive Cartesian base changes. -/
def actualUniversalSectionContraction :
    (actualMarkedFamilyOfUniversalSection F s).prestable.curve ⟶ pullback (p F) (s ≫ p F) :=
  actualPullbackUniversalSectionContraction F s ≫ (iteratedPullbackIso (p F) (p F) s).hom

/-- The Cartesian mark contracts to the original supplied point, with the
identity as its base projection. -/
theorem actualUniversalSectionContraction_mark :
    (actualMarkedFamilyOfUniversalSection F s).prestable.marks 0 ≫
        actualUniversalSectionContraction F s =
      pullback.lift s (𝟙 T) (Category.id_comp _).symm := by
  rw [actualUniversalSectionContraction, ← Category.assoc,
    actualPullbackUniversalSectionContraction_mark]
  apply pullback.hom_ext
  · simp only [Category.assoc, iteratedPullbackIso_fst, actualPullbackUniversalOriginalSection,
      actualContractionBaseChangedMark, pullback.lift_fst_assoc, pullback.diagonal_fst,
      Category.comp_id, pullback.lift_fst]
  · simp only [Category.assoc, iteratedPullbackIso_snd, actualPullbackUniversalOriginalSection,
      actualContractionBaseChangedMark, pullback.lift_snd]

end WP.AlgebraicGeometry.MarkedCurves
