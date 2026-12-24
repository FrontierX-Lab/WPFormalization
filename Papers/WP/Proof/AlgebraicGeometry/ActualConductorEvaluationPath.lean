import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealUnitOffSupport
import Papers.WP.Proof.Geometry.ActualIntrinsicCommonFrameMatching
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! Evaluation along the inverse of a genuine conductor inclusion
is independent of the actual pullback path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.IntrinsicConormalMatching

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1250000 in
-- The canonical beta comparison preserves the actual inclusion in the structure module.
theorem actualClosedIdeal_pullbackUnit_of_disjoint_hom
    {X D Y : Scheme.{0}} (d : D ⟶ X) [IsClosedImmersion d]
    (f : Y ⟶ X) [IsOpenImmersion f] (h : Disjoint (Set.range f) (Set.range d)) :
    (actualClosedIdeal_pullbackUnit_of_disjoint d f h).hom =
      (Scheme.Modules.pullback f).map (inclusion d) ≫ (unitPullbackIso f).hom := by
  unfold actualClosedIdeal_pullbackUnit_of_disjoint
  simp only [Iso.trans_hom, asIso_hom, actualClosedIdeal_unit_of_empty]
  exact beta_inclusion _ _ _ _ _

set_option maxHeartbeats 1150000 in
-- Both maps evaluate the same genuine localized Hom on the inverse of the unit framing.
private theorem unitSourceIso_naturality
    {X : Scheme.{0}} {I M N : X.Modules} (a : I ≅ unit X) (b : M ≅ N) :
    (unitSourceIso X a M).hom ≫ b.hom =
      (homIso X a b).hom ≫ (homUnitIso X N).hom := by
  apply schemeHom_ext_apply
  intro U φ
  rw [unitSourceIso, Iso.trans_hom, schemeHom_comp_apply, schemeHom_comp_apply,
    schemeHom_comp_apply, homUnitIso_app, homUnitIso_app]
  have hM : unitSectionEquiv X M U ((homIso X a (Iso.refl M)).hom.app U φ) =
      (WP.Geometry.ModuleHomSheaf.evaluation X I M U φ) (a.inv.app U (1 : Γ(X, U))) := by
    change unitSectionEquiv X M U
      (a.inv.over U ≫ φ ≫ (SheafOfModules.overFunctor X.ringCatSheaf U).map (𝟙 M)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [hM]
  rfl

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {I M : Z.Modules} (a : I ⟶ unit Z)

private abbrev P (f : X ⟶ Y) := Scheme.Modules.pullback f

/-- The original inclusion, identified with the unit after two
successive inverse images, is the same literal inclusion after the
composite inverse image. -/
theorem actualIteratedUnitInclusion_comp :
    (P f).map ((P g).map a ≫ (unitPullbackIso g).hom) ≫ (unitPullbackIso f).hom =
      (Scheme.Modules.pullbackComp f g).hom.app I ≫
        (P (f ≫ g)).map a ≫ (unitPullbackIso (f ≫ g)).hom := by
  have hUnit := unitPullback_comp f g
  change (Scheme.Modules.pullbackComp f g).inv.app (unit Z) ≫
      (P f).map (unitPullbackIso g).hom ≫ (unitPullbackIso f).hom =
    (unitPullbackIso (f ≫ g)).hom at hUnit
  have hNat := (Scheme.Modules.pullbackComp f g).hom.naturality a
  change (P f).map ((P g).map a) ≫ (Scheme.Modules.pullbackComp f g).hom.app (unit Z) =
    (Scheme.Modules.pullbackComp f g).hom.app I ≫ (P (f ≫ g)).map a at hNat
  rw [Functor.map_comp, Category.assoc, ← hUnit, ← Category.assoc _ ((P (f ≫ g)).map a),
    ← hNat, Category.assoc, Iso.hom_inv_id_app_assoc]

set_option maxHeartbeats 1850000 in
-- Paste the stock Hom inverse images and cancel their actual pullback comparison.
/-- If the pulled inclusion is invertible, evaluating the original Hom
after two successive inverse images agrees with evaluation after their
composite inverse image. -/
theorem actualUnitInclusionEvaluation_comp
    [IsIso ((P (f ≫ g)).map a)] :
    let c := (Scheme.Modules.pullbackComp f g).app I
    let e := (Scheme.Modules.pullbackComp f g).app M
    let b := asIso ((P (f ≫ g)).map a) ≪≫ unitPullbackIso (f ≫ g)
    let b' := c ≪≫ b
    let H := homSheaf Z I M
    (P f).map (comparison g I M) ≫
        comparison f ((P g).obj I) ((P g).obj M) ≫
        (unitSourceIso X b' ((P f).obj ((P g).obj M))).hom ≫ e.hom =
      (Scheme.Modules.pullbackComp f g).hom.app H ≫ comparison (f ≫ g) I M ≫
        (unitSourceIso X b ((P (f ≫ g)).obj M)).hom := by
  intro c e b b' H
  rw [comparison_horizontal]
  simp only [H, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [unitSourceIso_naturality, unitSourceIso, Iso.trans_hom, ← Category.assoc
    (homIso X c e).hom, homIso_comp_hom, Iso.trans_refl]


set_option maxHeartbeats 1400000 in
-- Pull the entire genuine unit-source evaluation through the canonical Hom map.
private theorem pullback_unitSourceIso_natural {Y Z : Scheme.{0}} (l : Z ⟶ Y)
    {I : Y.Modules} (t : unit Y ≅ I) (M : Y.Modules) :
    let P := Scheme.Modules.pullback l
    let w := (unitPullbackIso l).symm ≪≫ P.mapIso t
    P.map (unitSourceIso Y t.symm M).hom =
      comparison l I M ≫ (unitSourceIso Z w.symm (P.obj M)).hom := by
  intro P w
  have hn := comparison_naturality l I M t.hom (𝟙 M)
  change P.map (homIso Y t.symm (Iso.refl M)).hom ≫ comparison l (unit Y) M =
    comparison l I M ≫
      mapHom Z (P.obj I) (P.obj M) (P.map t.hom) (P.map (𝟙 M)) at hn
  rw [CategoryTheory.Functor.map_id] at hn
  change P.map (homIso Y t.symm (Iso.refl M)).hom ≫ comparison l (unit Y) M =
    comparison l I M ≫ (homIso Z (P.mapIso t).symm (Iso.refl (P.obj M))).hom at hn
  conv_lhs => rw [unitSourceIso, Iso.trans_hom, Functor.map_comp,
    ← comparison_unit_evaluation l M, ← Category.assoc, hn]
  simp only [unitEvaluationIso, unitSourceIso, Iso.trans_hom, Category.assoc,
    homIso_comp_hom_assoc, Iso.refl_trans, w, Iso.trans_symm]
  rfl

/-- Canonical conductor evaluation along the inverse of the actual
unit inclusion on the target of an inverse image. -/
def actualUnitInclusionEvaluation {X Z : Scheme.{0}} (f : X ⟶ Z)
    {I : Z.Modules} (a : I ⟶ unit Z) [IsIso ((P f).map a)] (M : Z.Modules) :
    (P f).obj (homSheaf Z I M) ⟶ (P f).obj M :=
  comparison f I M ≫
    (unitSourceIso X (asIso ((P f).map a) ≪≫ unitPullbackIso f) ((P f).obj M)).hom

set_option maxHeartbeats 2300000 in
-- Under the composite, the original inclusion produces the same inverse frame.
/-- On an open avoiding the conductor, pulling the actual conductor
evaluation to any further chart preserves the canonical evaluation. -/
theorem actualUnitInclusionEvaluation_map
    [IsIso ((P g).map a)] [IsIso ((P (f ≫ g)).map a)] :
    (P f).map (actualUnitInclusionEvaluation g a M) ≫
        (Scheme.Modules.pullbackComp f g).hom.app M =
      (Scheme.Modules.pullbackComp f g).hom.app (homSheaf Z I M) ≫
        actualUnitInclusionEvaluation (f ≫ g) a M := by
  let b₀ := asIso ((P g).map a) ≪≫ unitPullbackIso g
  let b := asIso ((P (f ≫ g)).map a) ≪≫ unitPullbackIso (f ≫ g)
  let c := (Scheme.Modules.pullbackComp f g).app I
  let e := (Scheme.Modules.pullbackComp f g).app M
  have hb : (P f).mapIso b₀ ≪≫ unitPullbackIso f = c ≪≫ b := by
    apply Iso.ext
    exact actualIteratedUnitInclusion_comp f g a
  have h := pullback_unitSourceIso_natural f b₀.symm ((P g).obj M)
  change (P f).map (unitSourceIso Y b₀ ((P g).obj M)).hom =
    comparison f ((P g).obj I) ((P g).obj M) ≫
      (unitSourceIso X ((P f).mapIso b₀ ≪≫ unitPullbackIso f) ((P f).obj ((P g).obj M))).hom at h
  rw [hb] at h
  change (P f).map (comparison g I M ≫ (unitSourceIso Y b₀ ((P g).obj M)).hom) ≫ e.hom =
    (Scheme.Modules.pullbackComp f g).hom.app (homSheaf Z I M) ≫
      comparison (f ≫ g) I M ≫ (unitSourceIso X b ((P (f ≫ g)).obj M)).hom
  rw [Functor.map_comp, h, Category.assoc, Category.assoc]
  exact actualUnitInclusionEvaluation_comp f g a

/-- Expressing the same actual map by an equal scheme morphism
preserves canonical evaluation along the inverse inclusion. -/
theorem actualUnitInclusionEvaluation_congr {X Z : Scheme.{0}} {f g : X ⟶ Z}
    (h : f = g) {I : Z.Modules} (a : I ⟶ unit Z)
    [IsIso ((P f).map a)] [IsIso ((P g).map a)] (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app (homSheaf Z I M) ≫
        actualUnitInclusionEvaluation g a M =
      actualUnitInclusionEvaluation f a M ≫ (Scheme.Modules.pullbackCongr h).hom.app M := by
  subst g
  simp [Scheme.Modules.pullbackCongr]

end WP.AlgebraicGeometry.MarkedCurves
