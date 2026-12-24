import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorBaseChange

/-! The canonical single-mark divisor section itself is preserved by
the true Cartesian dual-line comparison. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

@[reassoc] private theorem mapHom_compose (Z : Scheme.{0}) {A A' A'' B B' B'' : Z.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    mapHom Z A B a b ≫ mapHom Z A' B' a' b' = mapHom Z A B (a' ≫ a) (b ≫ b') := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  let F := SheafOfModules.overFunctor Z.ringCatSheaf U.unop
  change F.map a' ≫ (F.map a ≫ φ ≫ F.map b) ≫ F.map b' =
    F.map (a' ≫ a) ≫ φ ≫ F.map (b ≫ b')
  simp only [Functor.map_comp, Category.assoc]

private theorem homUnit_inv_target (Z : Scheme.{0}) {A B : Z.Modules} (f : A ⟶ B) :
    (homUnitIso Z A).inv ≫ mapHom Z (unit Z) A (𝟙 _) f = f ≫ (homUnitIso Z B).inv := by
  apply (cancel_mono (homUnitIso Z B).hom).mp
  have h : mapHom Z (unit Z) A (𝟙 _) f ≫ (homUnitIso Z B).hom =
      (homUnitIso Z A).hom ≫ f := by
    apply schemeHom_ext_apply
    intro U x
    rw [schemeHom_comp_apply, schemeHom_comp_apply, homUnitIso_app, homUnitIso_app]
    change unitSectionEquiv Z B U
      ((SheafOfModules.overFunctor Z.ringCatSheaf U).map (𝟙 (unit Z)) ≫ x ≫ f.over U) =
        f.app U (unitSectionEquiv Z A U x)
    have hMap := (SheafOfModules.overFunctor Z.ringCatSheaf U).map_id (unit Z)
    have hh := congrArg (fun m => unitSectionEquiv Z B U (m ≫ x ≫ f.over U)) hMap
    rw [Category.id_comp] at hh
    exact hh.trans rfl
  rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] private theorem comparison_naturality_for_section {X Y : Scheme.{0}}
    (f : X ⟶ Y) (A M : Y.Modules) (a : A ⟶ unit Y) (b : unit Y ⟶ M) :
    (Scheme.Modules.pullback f).map (mapHom Y (unit Y) (unit Y) a b) ≫ comparison f A M =
      comparison f (unit Y) (unit Y) ≫
        mapHom X _ _ ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b) :=
  comparison_naturality f (unit Y) (unit Y) a b

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
  (f : T ⟶ S) (k : Fin n)

local notation "X" => F.prestable.curve
local notation "G" => cartesianStableFamily F f
local notation "Y" => (cartesianStableFamily F f).prestable.curve
local notation "j" => pullback.fst F.prestable.projection f
local notation "U" => WP.Geometry.GlobalConormal.unitPullbackIso j
local notation "σ" => F.prestable.marks k
local notation "τ" => (cartesianStableFamily F f).prestable.marks k
local notation "B" => stableMarkedIdeal_baseChangeMap F f k
local notation "P" => Scheme.Modules.pullback j

set_option maxHeartbeats 1150000 in
-- The computation retains both original Hom comparison arrows and the canonical unit arrow.
/-- The canonical section of the original effective mark pulls back to
the canonical section of the actual Cartesian mark. -/
theorem actualSingleMarkDivisorSection_baseChange :
    (P).map (actualSingleMarkDivisorSection F k) ≫
      (actualSingleMarkDivisorLine_baseChangeIso F f k).hom =
        (U).hom ≫ actualSingleMarkDivisorSection G k := by
  let hB := stableMarkedIdeal_baseChangeMap_isIso F f k
  let E := asIso B
  have hIncl : E.inv ≫ (P).map (inclusion σ) ≫ (U).hom = inclusion τ := by
    have hh := beta_inclusion σ τ j f
      (cartesianMarks_fst F.prestable.projection f F.prestable.marks F.prestable.section_eq k)
    change E.hom ≫ inclusion τ = (P).map (inclusion σ) ≫ (U).hom at hh
    rw [← hh, Iso.inv_hom_id_assoc]
  have hUnit : (unitPullbackIso j).hom = (U).hom := rfl
  have hEval : (P).map (homUnitIso X (unit X)).inv ≫ comparison j (unit X) (unit X) =
      (unitEvaluationIso j (unit X)).inv := by
    apply (cancel_mono (unitEvaluationIso j (unit X)).hom).mp
    rw [Category.assoc, comparison_unit_evaluation, ← Functor.map_comp,
      Iso.inv_hom_id, Iso.inv_hom_id]
    exact (P).map_id _
  rw [actualSingleMarkDivisorLine_baseChangeIso, Iso.trans_hom, asIso_hom,
    actualSingleMarkDivisorSection, Functor.map_comp, Category.assoc,
    comparison_naturality_for_section_assoc, reassoc_of% hEval]
  rw [show (P).map (𝟙 (unit X)) = 𝟙 _ from (P).map_id _]
  change (unitEvaluationIso j (unit X)).inv ≫
    mapHom Y ((P).obj (unit X)) ((P).obj (unit X)) ((P).map (inclusion σ)) (𝟙 _) ≫
      mapHom Y ((P).obj (ideal σ)) ((P).obj (unit X)) E.inv (U).hom = _
  rw [unitEvaluationIso, unitSourceIso, Iso.trans_inv]
  change ((homUnitIso Y ((P).obj (unit X))).inv ≫
    mapHom Y (unit Y) ((P).obj (unit X)) (unitPullbackIso j).hom (𝟙 _)) ≫ _ = _
  rw [Category.assoc, mapHom_compose_assoc, mapHom_compose, Category.id_comp,
    Category.id_comp, hUnit, hIncl]
  rw [actualSingleMarkDivisorSection, ← Category.assoc]
  let d : (P).obj (unit X) ⟶ unit Y := (U).hom
  let b := mapHom Y (unit Y) (unit Y) (inclusion τ) (𝟙 _)
  change (homUnitIso Y ((P).obj (unit X))).inv ≫
    mapHom Y (unit Y) ((P).obj (unit X)) (inclusion τ) d =
      (d ≫ (homUnitIso Y (unit Y)).inv) ≫ b
  have hc := congrArg (fun x => x ≫ b) (homUnit_inv_target Y d)
  rw [← hc, Category.assoc, mapHom_compose, Category.comp_id, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
