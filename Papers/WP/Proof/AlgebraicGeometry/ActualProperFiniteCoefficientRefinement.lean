import Papers.WP.Proof.AlgebraicGeometry.ActualSeparatedFiniteStageDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFiniteStageProperness
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientAffineLimit

/-! Separatedness and properness descend along the actual finite
coefficient subalgebras, with the original Cartesian comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

namespace ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev D := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec
private abbrev C := affineFiniteCoefficientSchemeCone K R

abbrev stageSpec (s : Finset R) :=
  Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s))

abbrev baseMap (s : Finset R) : Spec (CommRingCat.of R) ⟶ stageSpec K R s :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineFiniteCoefficientAlgebra K R s) R))

abbrev stages (s : Finset R) := Over.forget (op s) ⋙ D K R

def toStage (s : Finset R) :
    stages K R s ⟶ (Functor.const (Over (op s))).obj (stageSpec K R s) where
  app j := (D K R).map j.hom
  naturality := by
    intro j k f
    change (D K R).map f.left ≫ (D K R).map k.hom = (D K R).map j.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

abbrev stageCone (s : Finset R) := (C K R).whisker (Over.forget (op s))

theorem stageCone_base (s : Finset R) (j : Over (op s)) :
    (stageCone K R s).π.app j ≫ (toStage K R s).app j = baseMap K R s :=
  (C K R).w j.hom

def stageCone_isLimit (s : Finset R) : IsLimit (stageCone K R s) := by
  classical
  exact (Functor.Initial.isLimitWhiskerEquiv (Over.forget (op s)) (C K R)).symm
    (affineFiniteCoefficientSchemeCone_isLimit K R)

instance stageMap_isAffine {s : Finset R} {i j : Over (op s)} (u : i ⟶ j) :
    IsAffineHom ((stages K R s).map u) := by
  change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map u.left.unop))
  infer_instance

instance stageObject_isAffine {s : Finset R} (i : Over (op s)) :
    IsAffine ((stages K R s).obj i) := by
  change IsAffine (stageSpec K R i.left.unop)
  infer_instance

instance stageSpec_isNoetherian (s : Finset R) : IsNoetherian (stageSpec K R s) := by
  have := affineFiniteCoefficientAlgebra_isNoetherian K R s
  infer_instance

instance stageObject_isNoetherian {s : Finset R} (i : Over (op s)) :
    IsNoetherian ((stages K R s).obj i) := stageSpec_isNoetherian K R i.left.unop

instance stageCone_compact (s : Finset R) : CompactSpace ↥(stageCone K R s).pt := by
  change CompactSpace ↥(Spec (CommRingCat.of R))
  infer_instance

private instance stageProjection_isAffine {s : Finset R} (i : Over (op s)) :
    IsAffineHom ((toStage K R s).app i) := by
  change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map i.hom.unop))
  infer_instance

private theorem stagePullbackBase (s : Finset R)
    {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R s) (i : Over (op s)) :
    IsPullback ((actualBaseChangedAffineTransitionCone (stages K R s) (toStage K R s)
      p (stageCone K R s) (baseMap K R s) (stageCone_base K R s)).π.app i)
      (pullback.fst (baseMap K R s) p) (pullback.fst ((toStage K R s).app i) p)
      (baseMap K R i.left.unop) :=
  actualBaseChangedAffineTransitionCone_π_isPullback (stages K R s) (toStage K R s)
    p (stageCone K R s) (baseMap K R s) (stageCone_base K R s) i

end ActualFiniteCoefficientStage

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- Actual separatedness over the original ring gives an actual
separated model at a larger finite coefficient ring. -/
theorem exists_actualSeparatedFiniteCoefficientRefinement (s : Finset R)
    {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ stageSpec K R s) [LocallyOfFiniteType p]
    [IsSeparated (pullback.fst (baseMap K R s) p)] :
    ∃ i : Over (op s), IsSeparated (pullback.fst ((toStage K R s).app i) p) :=
  exists_actualSeparatedFiniteStage_scalarModel (stages K R s) (toStage K R s)
    (stageCone K R s) (baseMap K R s) (stageCone_base K R s) (stageCone_isLimit K R s) p

/-- Actual properness over the original ring gives an actual proper
model at a larger finite coefficient ring, for a separated initial model. -/
theorem exists_actualProperFiniteCoefficientRefinement (s : Finset R)
    {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ stageSpec K R s)
    [IsSeparated p] [LocallyOfFiniteType p] [IsProper (pullback.fst (baseMap K R s) p)] :
    ∃ i : Over (op s), IsProper (pullback.fst ((toStage K R s).app i) p) :=
  exists_actualNoetherianFiniteStageProper K (affineFiniteCoefficientAlgebra K R s)
    (stages K R s) (toStage K R s) (stageCone K R s) (baseMap K R s)
    (stageCone_base K R s) (stageCone_isLimit K R s) p

/-- A Noetherian model whose actual scalar extension is proper admits
a proper refinement preserving the supplied base-change-stable property. -/
theorem exists_actualProperFiniteCoefficientRefinement_with_property
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    (s : Finset R)
    {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ stageSpec K R s)
    [LocallyOfFinitePresentation p] (hQ : Q p)
    [IsProper (pullback.fst (baseMap K R s) p)] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : pullback (baseMap K R s) p ≅ pullback (baseMap K R w) pZ),
      Q pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst (baseMap K R w) pZ =
        pullback.fst (baseMap K R s) p := by
  obtain ⟨i, hi⟩ := exists_actualSeparatedFiniteCoefficientRefinement K R s p
  let Y' := pullback ((toStage K R s).app i) p
  let p' : Y' ⟶ stageSpec K R i.left.unop := pullback.fst ((toStage K R s).app i) p
  have hQ' : Q p' := MorphismProperty.pullback_fst _ _ hQ
  have _ : LocallyOfFinitePresentation p' :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst ((toStage K R s).app i) p))
  have _ : IsSeparated p' := hi
  have _ : IsNoetherian Y' := by
    have _ : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian p'
    have _ : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace p'
    exact {}
  let L₁ := (stagePullbackBase K R s p i).flip
  have _ : IsProper (pullback.fst (baseMap K R i.left.unop) p') := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsProper L₁.isoPullback.hom _).mp
    rw [L₁.isoPullback_hom_fst]
    infer_instance
  obtain ⟨j, hj⟩ := exists_actualProperFiniteCoefficientRefinement K R i.left.unop p'
  let pZ := pullback.fst ((toStage K R i.left.unop).app j) p'
  let L₂ := (stagePullbackBase K R i.left.unop p' j).flip
  refine ⟨j.left.unop, _, pZ, L₁.isoPullback ≪≫ L₂.isoPullback,
    MorphismProperty.pullback_fst _ _ hQ', hj, ?_⟩
  rw [Iso.trans_hom, Category.assoc, L₂.isoPullback_hom_fst, L₁.isoPullback_hom_fst]


/-- A smooth Noetherian model whose actual scalar extension is proper
admits a smooth proper finite-coefficient refinement. -/
theorem exists_actualSmoothProperFiniteCoefficientRefinement (s : Finset R)
    {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ stageSpec K R s) [Smooth p]
    [IsProper (pullback.fst (baseMap K R s) p)] :
    ∃ (w : Finset R) (Z : Scheme.{0}) (pZ : Z ⟶ stageSpec K R w)
      (E : pullback (baseMap K R s) p ≅ pullback (baseMap K R w) pZ),
      Smooth pZ ∧ IsProper pZ ∧ E.hom ≫ pullback.fst (baseMap K R w) pZ =
        pullback.fst (baseMap K R s) p :=
  exists_actualProperFiniteCoefficientRefinement_with_property K R @Smooth s p inferInstance

end WP.AlgebraicGeometry.MarkedCurves
