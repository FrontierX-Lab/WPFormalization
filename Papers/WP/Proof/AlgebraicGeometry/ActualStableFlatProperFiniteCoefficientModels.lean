import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageFlatAffineModelAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFlatAffineCoefficientCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelScalarRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteCoefficientModels

/-! The true arbitrary stable marked curve has a flat refinement of its
actual proper finite-coefficient model with nodal geometric fibres. The model
recovers the same original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev D := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec
private abbrev C := affineFiniteCoefficientSchemeCone K R

private theorem exists_actualRefinedScalarComparison {X Y : Scheme.{0}} {w z : Finset R}
    (u : op z ⟶ op w) (p : Y ⟶ stageSpec K R w) (g : X ⟶ Spec (CommRingCat.of R))
    (E : X ≅ pullback (baseMap K R w) p) (hE : E.hom ≫ pullback.fst _ _ = g) :
    ∃ E' : X ≅ pullback (baseMap K R z) (pullback.fst ((D K R).map u) p),
      E'.hom ≫ pullback.fst _ _ = g := by
  let a : Empty → (Spec (CommRingCat.of R) ⟶ X) := fun e ↦ e.elim
  let b : Empty → (stageSpec K R w ⟶ Y) := fun e ↦ e.elim
  have ha (j : Empty) : a j ≫ g = 𝟙 _ := j.elim
  have hb (j : Empty) : b j ≫ p = 𝟙 _ := j.elim
  have hRead (j : Empty) : a j ≫ E.hom ≫ pullback.snd _ _ = baseMap K R w ≫ b j := j.elim
  obtain ⟨E', hE', _⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap K R z) ((D K R).map u) (baseMap K R w) ((C K R).w u)
    p g E hE a ha b hb hRead
  exact ⟨E', hE'⟩

private theorem actualNodalFieldFibres_of_iso {X Y S : Scheme.{0}}
    (p : X ⟶ S) (q : Y ⟶ S) (E : X ≅ Y) (hE : E.hom ≫ q = p)
    (h : HasActualNodalFieldFibres p) : HasActualNodalFieldFibres q := by
  intro L _ y
  let e := asIso (pullback.map p y q y E.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hE.symm) (by simp))
  have he : e.hom ≫ pullback.snd q y = pullback.snd p y := by
    simp [e, pullback.map]
  exact atWorstNodal_transport e _ he (h L y)

set_option maxHeartbeats 1200000 in
-- Supply the actual finite coefficient transition with its diagram object types.
private theorem actualRefinedFlatAffineCoefficientChart_nodal
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)} {x : X}
    (c : ActualFlatAffineCoefficientChart K R p x)
    {z : Finset R} (v : op z ⟶ op c.stage)
    (h : HasActualNodalFieldFibres c.projection) :
    HasActualNodalFieldFibres (pullback.fst ((D K R).map v) c.projection) := by
  refine @actualNodalFieldFibres_pullback_fst _ ((D K R).obj (op c.stage))
    ((D K R).obj (op z)) c.projection ((D K R).map v) ?_
  exact h

set_option maxHeartbeats 3600000 in
-- The actual scalar comparisons are retained for the target and the finite family of charts.
/-- Any chosen proper finitely presented coefficient model that recovers
the original stable curve has a flat refinement of that same model,
with nodal fibres over every field-valued point of the new base. -/
theorem exists_actualStableMarkedCurveProperModelFlatNodalRefinement
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    {w : Finset R} {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R w)
    [IsProper p] [LocallyOfFinitePresentation p]
    (E : F.prestable.curve ≅ pullback (baseMap K R w) p)
    (hE : E.hom ≫ pullback.fst (baseMap K R w) p = F.prestable.projection) :
    ∃ i : Over (op w),
      let p' := pullback.fst ((toStage K R w).app i) p
      Flat p' ∧ HasActualNodalFieldFibres p' := by
  classical
  obtain ⟨s, cN, hCover⟩ := exists_actualStableFlatNodalAffineCoefficientCover K R F
  let J := ↥s
  let Chart (j : J) := ActualFlatAffineCoefficientChart K R F.prestable.projection j.1
  have hCharts : ∃ c : ∀ j : J, Chart j,
      (∀ j, HasActualNodalFieldFibres (c j).projection) ∧
      ∀ x : F.prestable.curve, ∃ j, x ∈ Set.range (c j).intoOriginal :=
    ⟨fun j ↦ (cN j).1, fun j ↦ (cN j).2, hCover⟩
  clear hCover cN
  obtain ⟨c, hChartNodal, hCover⟩ := hCharts
  let v := Finset.univ.biUnion (fun j : J ↦ (c j).stage)
  let z := w ∪ v
  let u : op z ⟶ op w := (homOfLE (show w ≤ z from Finset.subset_union_left)).op
  let uC (j : J) : op z ⟶ op (c j).stage :=
    (homOfLE (show (c j).stage ≤ z from fun r hr ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hr⟩))).op
  let p' := pullback.fst ((D K R).map u) p
  let r (j : J) := pullback.fst ((D K R).map (uC j)) (c j).projection
  let _ : IsProper p' := MorphismProperty.pullback_fst _ _ (inferInstance : IsProper p)
  let _ : LocallyOfFinitePresentation p' :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
  have _ (j : J) : QuasiCompact (r j) := by
    let _ : IsAffine (c j).model := (c j).affine
    let _ : IsAffineHom (c j).projection := inferInstance
    exact MorphismProperty.pullback_fst _ _ (inferInstance : QuasiCompact (c j).projection)
  have _ (j : J) : QuasiSeparated (r j) := by
    let _ : IsAffine (c j).model := (c j).affine
    let _ : IsAffineHom (c j).projection := inferInstance
    exact MorphismProperty.pullback_fst _ _ (inferInstance : QuasiSeparated (c j).projection)
  have _ (j : J) : LocallyOfFinitePresentation (r j) :=
    MorphismProperty.pullback_fst _ _ (c j).finitePresentation
  have _ (j : J) : Flat (r j) := MorphismProperty.pullback_fst _ _ (c j).flat
  obtain ⟨E', hE'⟩ := exists_actualRefinedScalarComparison K R u p F.prestable.projection E hE
  have hTarget : E'.hom ≫ pullback.fst (baseMap K R z) p' = F.prestable.projection := hE'
  choose e hRead using fun j : J ↦
    exists_actualRefinedScalarComparison K R (uC j) (c j).projection
      ((c j).intoOriginal ≫ F.prestable.projection) (c j).original (c j).original_over
  let f (j : J) : pullback (baseMap K R z) (r j) ⟶ pullback (baseMap K R z) p' :=
    (e j).inv ≫ (c j).intoOriginal ≫ E'.hom
  have hF (j : J) : f j ≫ pullback.fst (baseMap K R z) p' = pullback.fst (baseMap K R z) (r j) := by
    simp only [f, Category.assoc]
    rw [hTarget]
    exact (congrArg ((e j).inv ≫ ·) (hRead j).symm).trans (Iso.inv_hom_id_assoc (e j) _)
  have _ (j : J) : Etale (f j) := by
    let _ : Etale (c j).intoOriginal := (c j).etale
    change Etale ((e j).inv ≫ (c j).intoOriginal ≫ E'.hom)
    infer_instance
  have hSurj (x : ↥(pullback (baseMap K R z) p')) : ∃ j, x ∈ Set.range (f j) := by
    obtain ⟨x₀, rfl⟩ := E'.hom.homeomorph.surjective x
    obtain ⟨j, y, hy⟩ := hCover x₀
    refine ⟨j, (e j).hom y, ?_⟩
    change (((e j).hom ≫ (e j).inv) ≫ (c j).intoOriginal ≫ E'.hom) y = E'.hom x₀
    rw [Iso.hom_inv_id, Category.id_comp, Scheme.Hom.comp_apply, hy]
  have hN := fun j : J =>
    actualRefinedFlatAffineCoefficientChart_nodal K R (c j) (uC j) (hChartNodal j)
  obtain ⟨j, hj, hNodal⟩ := exists_actualFiniteStageFlatNodal_of_originalEtaleFlatNodalModels
    (stages K R z) (toStage K R z) p' r (stageCone K R z) (baseMap K R z)
    (stageCone_base K R z) (stageCone_isLimit K R z) f hF hSurj hN
  let v' := (toStage K R z).app j
  let k : Over (op w) := Over.mk (j.hom ≫ u)
  let g' := (toStage K R w).app k
  have hMap : g' = v' ≫ (D K R).map u := (D K R).map_comp _ _
  let P := pullbackRightPullbackFstIso ((D K R).map u) p v' ≪≫ pullback.congrHom hMap.symm rfl
  have hProj : P.hom ≫ pullback.fst g' p = pullback.fst v' p' := by
    simp [P, p', pullback.congrHom]
  refine ⟨k, (MorphismProperty.cancel_left_of_respectsIso @Flat P.hom _).mp ?_,
    actualNodalFieldFibres_of_iso _ _ P hProj hNodal⟩
  change Flat (P.hom ≫ pullback.fst g' p)
  rwa [hProj]

/-- Any chosen proper finitely presented coefficient model that recovers
the original stable curve has a flat refinement of that same model. -/
theorem exists_actualStableMarkedCurveProperModelFlatRefinement
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    {w : Finset R} {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R w)
    [IsProper p] [LocallyOfFinitePresentation p]
    (E : F.prestable.curve ≅ pullback (baseMap K R w) p)
    (hE : E.hom ≫ pullback.fst (baseMap K R w) p = F.prestable.projection) :
    ∃ i : Over (op w), Flat (pullback.fst ((toStage K R w).app i) p) := by
  obtain ⟨i, hFlat, _⟩ := exists_actualStableMarkedCurveProperModelFlatNodalRefinement K R F p E hE
  exact ⟨i, hFlat⟩

/-- The same entire original ordered marked family is recovered from
a proper, flat and finitely presented finite coefficient model. -/
theorem exists_actualStableMarkedCurveFlatProperFiniteCoefficientMarkedModel
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) [Algebra ℂ R] :
    ∃ (w : Finset R) (Y : Scheme.{0}) (p : Y ⟶ stageSpec ℂ R w)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) p)
      (b : Fin n → (stageSpec ℂ R w ⟶ Y)),
      IsProper p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, b j ≫ p = 𝟙 _) ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ b j) := by
  obtain ⟨w, Y, p, E, b, hFP, hProper, hE, hb, hRead⟩ :=
    exists_actualStableMarkedCurveProperFiniteCoefficientModel R g n F
  let _ : LocallyOfFinitePresentation p := hFP
  let _ : IsProper p := hProper
  obtain ⟨i, hFlat⟩ := exists_actualStableMarkedCurveProperModelFlatRefinement ℂ R F p E hE
  let v := (toStage ℂ R w).app i
  let p' := pullback.fst v p
  let b' (j : Fin n) := actualScalarSection v p (b j) (hb j)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap ℂ R i.left.unop) v (baseMap ℂ R w) (stageCone_base ℂ R w i) p
    F.prestable.projection E hE F.prestable.marks F.prestable.section_eq b hb hRead
  exact ⟨i.left.unop, _, p', E', b', inferInstance, hFlat, inferInstance, hE',
    fun j ↦ actualScalarSection_fst v p (b j) (hb j), hRead'⟩

end WP.AlgebraicGeometry.MarkedCurves
