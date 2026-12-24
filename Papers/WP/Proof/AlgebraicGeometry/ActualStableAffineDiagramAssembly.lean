import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyArrowDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineBasisSchemeGluing
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverFamilyAssembly

/-! Gluing Cartesian diagrams of stable marked families on the full affine basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

variable {U B : Scheme.{0}} [IsLocallyNoetherian B] {g n : ℕ}

/-- Regard a family as a test over its given ground map. -/
abbrev asTest (s : B ⟶ U) (F : StableMarkedCurveFamily B g n) :
    StableMarkedFamilyOver U g n :=
  ⟨B, inferInstance, s, F⟩

/-- Regard a family on one affine open as a test over the original ground scheme. -/
abbrev affineTest (s : B ⟶ U) (i : B.affineOpens)
    (F : StableMarkedCurveFamily (Spec Γ(B, i.val)) g n) :
    StableMarkedFamilyOver U g n :=
  ⟨_, LocallyOfFiniteType.isLocallyNoetherian (stableAffineOpenBase i),
    stableAffineOpenBase i ≫ s, F⟩

/-- A family on each affine open with actual Cartesian restriction arrows. -/
structure AffineStableDiagram (s : B ⟶ U) (g n : ℕ) where
  family : ∀ i : B.affineOpens, StableMarkedCurveFamily (Spec Γ(B, i.val)) g n
  map : ∀ {i j : B.affineOpens}, (i ⟶ j) → (affineTest s i (family i) ⟶ affineTest s j (family j))
  map_base : ∀ {i j : B.affineOpens} (f : i ⟶ j), (map f).baseMap = stableAffineOpenBaseMap f
  ident : ∀ i : B.affineOpens, map (𝟙 i) = 𝟙 _
  comp : ∀ {i j k : B.affineOpens} (f : i ⟶ j) (e : j ⟶ k), map (f ≫ e) = map f ≫ map e

namespace AffineStableDiagram

variable {s : B ⟶ U} (D : AffineStableDiagram s g n)

private abbrev p (i : B.affineOpens) := (D.family i).prestable.projection

private def schemeDiagram : B.affineOpens ⥤ Scheme.{0} where
  obj i := (D.family i).prestable.curve
  map f := (D.map f).totalMap
  map_id i := congrArg Arrow.totalMap (D.ident i)
  map_comp f e := congrArg Arrow.totalMap (D.comp f e)

private theorem cartesian {i j : B.affineOpens} (f : i ⟶ j) :
    IsPullback (D.schemeDiagram.map f) (D.p i) (D.p j) (stableAffineOpenBaseMap f) := by
  rw [← D.map_base f]
  exact (D.map f).square

private def projectionMap : D.schemeDiagram ⟶ (Functor.const B.affineOpens).obj B where
  app i := D.p i ≫ stableAffineOpenBase i
  naturality {i j} f := by
    change D.schemeDiagram.map f ≫ D.p j ≫ stableAffineOpenBase j =
      (D.p i ≫ stableAffineOpenBase i) ≫ 𝟙 B
    rw [Category.comp_id, ← Category.assoc, (D.cartesian f).w,
      Category.assoc, stableAffineOpenBaseMap_fromSpec]

private instance {i j : B.affineOpens} (f : i ⟶ j) : IsOpenImmersion (D.schemeDiagram.map f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (D.cartesian f).flip inferInstance

private theorem same_range {X Y : Scheme.{0}} {a b : X ⟶ Y}
    [IsOpenImmersion a] [IsOpenImmersion b] (e : a = b) : a.opensRange = b.opensRange := by
  subst b
  rfl

private theorem map_range {i j : B.affineOpens} (f : i ⟶ j) :
    (D.schemeDiagram.map f).opensRange = (D.projectionMap.app j) ⁻¹ᵁ i.val := by
  have hf : (stableAffineOpenBaseMap f).opensRange = (j.property.fromSpec) ⁻¹ᵁ i.val := by
    have hComp : IsPullback (stableAffineOpenBaseMap f) (𝟙 _) j.property.fromSpec
        i.property.fromSpec := by
      apply IsPullback.flip
      exact IsPullback.of_horiz_isIso_mono
        ⟨(Category.id_comp _).trans (stableAffineOpenBaseMap_fromSpec f).symm⟩
    rw [same_range hComp.isoPullback_hom_fst.symm, Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst, i.property.opensRange_fromSpec]
  rw [same_range (D.cartesian f).isoPullback_hom_fst.symm,
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst, hf]
  rfl

private instance : (D.schemeDiagram ⋙ Scheme.forget).IsLocallyDirected :=
  actualAffineBasisSchemeDiagram_isLocallyDirected D.schemeDiagram D.projectionMap D.map_range

private abbrev q := actualAffineBasisGluedProjection D.schemeDiagram D.projectionMap
private abbrev ι (i : B.affineOpens) := colimit.ι D.schemeDiagram i
private abbrev mark (l : Fin n) (i : B.affineOpens) :=
  (D.family i).prestable.marks l ≫ D.ι i

private theorem mark_agrees (l : Fin n) {i j : (affineBasis B).I₀} (f : i ⟶ j) :
    Scheme.Cover.trans (affineBasis B) f ≫ D.mark l j = D.mark l i := by
  have e : Scheme.Cover.trans (affineBasis B) f = stableAffineOpenBaseMap (S := B) f := by
    apply (cancel_mono ((affineBasis B).f j)).mp
    exact (Scheme.Cover.trans_map (affineBasis B) f).trans (stableAffineOpenBaseMap_fromSpec f).symm
  rw [e, ← D.map_base f]
  unfold mark
  rw [← Category.assoc, ← (D.map f).marks l, Category.assoc]
  exact congrArg ((D.family i).prestable.marks l ≫ ·) (colimit.w D.schemeDiagram f)

private abbrev gluedMark (l : Fin n) :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected (affineBasis B) (D.mark l) (D.mark_agrees l)

private theorem mark_chart (i : B.affineOpens) (l : Fin n) :
    stableAffineOpenBase i ≫ D.gluedMark l = D.mark l i :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (affineBasis B) (D.mark l) (D.mark_agrees l) i

private theorem mark_section (l : Fin n) : D.gluedMark l ≫ D.q = 𝟙 B := by
  apply Scheme.Cover.hom_ext (affineBasis B)
  intro i
  change stableAffineOpenBase i ≫ _ = _
  rw [← Category.assoc, D.mark_chart, Category.comp_id]
  unfold mark ι q
  rw [Category.assoc, actualAffineBasisGluedProjection_chart]
  change (D.family i).prestable.marks l ≫ D.p i ≫ stableAffineOpenBase i = _
  rw [← Category.assoc, (D.family i).prestable.section_eq, Category.id_comp]
  rfl

private def charts : StableMarkedOpenCharts (g := g) (affineBasis B) D.q D.gluedMark where
  family := D.family
  map := D.ι
  cartesian i := actualAffineBasisGluedProjection_chart_isPullback D.schemeDiagram
    D.projectionMap D.map_range i (D.p i) rfl
  marks i l := (D.mark_chart i l).symm

/-- The glued family has the original affine charts, including all ordered marks. -/
def assemble : StableMarkedCurveFamily B g n := D.charts.assembleStable D.mark_section

/-- The original charts form a Cartesian cocone to the glued family. -/
def inclusion (i : B.affineOpens) : affineTest s i (D.family i) ⟶ asTest s D.assemble where
  baseMap := stableAffineOpenBase i
  totalMap := D.ι i
  ground_eq := rfl
  square := D.charts.cartesian i
  marks := D.charts.marks i

theorem inclusion_base (i : B.affineOpens) :
    (D.inclusion i).baseMap = stableAffineOpenBase i := rfl

theorem map_inclusion {i j : B.affineOpens} (f : i ⟶ j) :
    D.map f ≫ D.inclusion j = D.inclusion i := by
  apply Arrow.ext
  · change (D.map f).baseMap ≫ stableAffineOpenBase j = stableAffineOpenBase i
    rw [D.map_base, stableAffineOpenBaseMap_fromSpec]
  · exact colimit.w D.schemeDiagram f

end AffineStableDiagram

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
