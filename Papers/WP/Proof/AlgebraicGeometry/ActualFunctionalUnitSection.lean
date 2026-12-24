import Papers.WP.Proof.AlgebraicGeometry.ActualLineFrameFunctionalCoefficients
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineSectionNormalization

/-! The genuine unit-valued functional supplies a genuine section of the
dual line and generates wherever its actual pullback is an isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Regard an actual unit-valued module functional as an actual section of
its original dual sheaf. -/
def actualFunctionalUnitSection {X : Scheme.{0}} {M : X.Modules} (t : M ⟶ unit X) :
    unit X ⟶ homSheaf X M (unit X) :=
  (homUnitIso X (unit X)).inv ≫ mapHom X (unit X) (unit X) t (𝟙 _)

set_option maxHeartbeats 1100000 in
-- The real module-Hom comparison is used on the whole actual dual section.
/-- Where the actual pulled functional is invertible and the actual Hom
pullback comparison is invertible, its unit-source dual section generates. -/
theorem actualFunctionalUnitSection_pullback_isIso {X Y : Scheme.{0}}
    (f : Y ⟶ X) {M : X.Modules} (t : M ⟶ unit X)
    [IsIso (pullUnitFunctional f t)] [IsIso (comparison f M (unit X))] :
    IsIso (actualMarkedLinePullSection f (actualFunctionalUnitSection t)) := by
  let P := Scheme.Modules.pullback f
  let E := unitPullbackIso f
  let : IsIso (P.map t) := by
    have h : IsIso (P.map t ≫ E.hom) := inferInstanceAs (IsIso (pullUnitFunctional f t))
    exact IsIso.of_isIso_comp_right (P.map t) E.hom
  let : IsIso (comparison f (unit X) (unit X)) := by
    have hComp : IsIso (comparison f (unit X) (unit X) ≫ (unitEvaluationIso f (unit X)).hom) := by
      rw [comparison_unit_evaluation]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (unitEvaluationIso f (unit X)).hom
  have hComp : IsIso (P.map (actualFunctionalUnitSection t) ≫ comparison f M (unit X)) := by
    rw [actualFunctionalUnitSection, P.map_comp, Category.assoc,
      comparison_naturality f (unit X) (unit X)]
    rw [show P.map (𝟙 (unit X)) = 𝟙 _ from P.map_id _]
    change IsIso (_ ≫ _ ≫ (homIso Y (asIso (P.map t)).symm (Iso.refl _)).hom)
    infer_instance
  let : IsIso (P.map (actualFunctionalUnitSection t)) :=
    IsIso.of_isIso_comp_right _ (comparison f M (unit X))
  change IsIso (E.inv ≫ P.map (actualFunctionalUnitSection t))
  infer_instance

set_option maxHeartbeats 950000 in
-- The inverse unit frame is evaluated on the whole original Hom module.
/-- The dual-line section gives the original whole functional on its
actual global open. -/
theorem actualFunctionalUnitSection_atTop {X : Scheme.{0}} {M : X.Modules} (t : M ⟶ unit X) :
    (actualFunctionalUnitSection t).app ⊤ (1 : Γ(X, ⊤)) = t.over ⊤ := by
  let h := homUnitIso X (unit X)
  let E := SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens)
  have hUnit : h.inv.app ⊤ (1 : Γ(X, ⊤)) = 𝟙 ((unit X).over ⊤) := by
    apply (unitSectionEquiv X (unit X) ⊤).injective
    have hComp := congrArg (fun f : unit X ⟶ unit X => f.app ⊤ (1 : Γ(X, ⊤))) h.inv_hom_id
    change h.hom.app ⊤ (h.inv.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤)) at hComp
    exact hComp
  change E.map t ≫ h.inv.app ⊤ (1 : Γ(X, ⊤)) ≫ E.map (𝟙 (unit X)) = E.map t
  rw [hUnit, E.map_id, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1000000 in
-- Evaluation keeps the dependent Hom module on the actual top open.
/-- A genuine frame identifies the actual dual-line section with the
original functional evaluated on the original generating unit. -/
theorem actualFunctionalUnitSection_frame {X : Scheme.{0}} {M : X.Modules}
    (a : unit X ≅ M) (t : M ⟶ unit X) :
    actualFunctionalUnitSection t ≫ (homIso X a.symm (Iso.refl (unit X))).hom ≫
      (homUnitIso X (unit X)).hom = a.hom ≫ t := by
  apply (actualGlobalUnitSectionEquiv (unit X)).injective
  simp only [actualGlobalUnitSectionEquiv_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  let E := SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens)
  change (homUnitIso X (unit X)).hom.app ⊤
      (E.map a.hom ≫ (actualFunctionalUnitSection t).app ⊤ (1 : Γ(X, ⊤)) ≫ E.map (𝟙 _)) = _
  rw [actualFunctionalUnitSection_atTop, E.map_id, Category.comp_id, homUnitIso_app]
  rw [← E.map_comp]
  rfl

private theorem localPullSection_over_top {X Y : Scheme.{0}} (f : Y ⟶ X)
    {M : X.Modules} (t : M ⟶ unit X) :
    localPullSection f M (unit X) ⊤ (t.over ⊤) =
      ((Scheme.Modules.pullback f).map t).over ⊤ := by
  let P := Scheme.Modules.pullback f
  let EX := SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens)
  let EY := SheafOfModules.overFunctor Y.ringCatSheaf (f ⁻¹ᵁ (⊤ : X.Opens))
  have e := localPullSection_naturality f (unit X) (unit X) t (𝟙 _) ⊤
    (𝟙 ((unit X).over ⊤))
  change localPullSection f M (unit X) ⊤ (EX.map t ≫ 𝟙 _ ≫ EX.map (𝟙 _)) =
    EY.map (P.map t) ≫ localPullSection f (unit X) (unit X) ⊤ (𝟙 _) ≫ EY.map (P.map (𝟙 _)) at e
  rw [EX.map_id, Category.comp_id, P.map_id, EY.map_id, Category.comp_id,
    localPullSection_id, Category.comp_id] at e
  exact e

private theorem section_followed_by_unit {Y : Scheme.{0}} {N L : Y.Modules}
    (s : unit Y ⟶ homSheaf Y N L) (a : N ⟶ L) (u : L ⟶ unit Y)
    (h : actualGlobalUnitSectionEquiv (homSheaf Y N L) s = a.over ⊤) :
    s ≫ mapHom Y N L (𝟙 N) u = actualFunctionalUnitSection (a ≫ u) := by
  apply (actualGlobalUnitSectionEquiv (homSheaf Y N (unit Y))).injective
  rw [actualGlobalUnitSectionEquiv_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    actualGlobalUnitSectionEquiv_apply, actualFunctionalUnitSection_atTop]
  rw [actualGlobalUnitSectionEquiv_apply] at h
  let E := SheafOfModules.overFunctor Y.ringCatSheaf (⊤ : Y.Opens)
  change E.map (𝟙 N) ≫ s.app ⊤ (1 : Γ(Y, ⊤)) ≫ E.map u = E.map (a ≫ u)
  rw [h, E.map_id, Category.id_comp, E.map_comp]

-- Express the pullback at the level of arbitrary modules before specializing
-- either argument to an internal Hom sheaf.
private theorem pull_section_adjoint_at_top
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (h : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (A : X.Modules) (B : Y.Modules) (e : (Scheme.Modules.pullback f).obj A ⟶ B)
    (a : unit X ⟶ A) :
    actualGlobalUnitSectionEquiv B (actualMarkedLinePullSection f a ≫ e) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv A B e).app ⊤
        (actualGlobalUnitSectionEquiv A a) := by
  rw [actualMarkedLinePullSection, Category.assoc]
  exact actualGlobalUnitSectionEquiv_pullback q p f h A B e a

private theorem comparison_on_functional {X Y : Scheme.{0}}
    (f : Y ⟶ X) {M : X.Modules} (t : M ⟶ unit X) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (comparison f M (unit X))).app
      ⊤ (actualGlobalUnitSectionEquiv _ (actualFunctionalUnitSection t)) =
        ((Scheme.Modules.pullback f).map t).over ⊤ := by
  rw [comparison_adjunction, actualGlobalUnitSectionEquiv_apply, actualFunctionalUnitSection_atTop]
  exact localPullSection_over_top f t

set_option maxHeartbeats 1300000 in
-- Actual coordinate evaluation is via the unit of the same module pullback adjunction.
/-- Pulling back a whole dual-line section transports the original
functional through the canonical Hom comparison on the affine ground. -/
theorem actualFunctionalUnitSection_pullback_over_affine_ground
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (h : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    {M : X.Modules} (t : M ⟶ unit X) :
    actualMarkedLinePullSection f (actualFunctionalUnitSection t) ≫ comparison f M (unit X) ≫
      mapHom Y _ _ (𝟙 _) (unitPullbackIso f).hom =
        actualFunctionalUnitSection (pullUnitFunctional f t) := by
  let P := Scheme.Modules.pullback f
  let A := homSheaf X M (unit X)
  let B := homSheaf Y (P.obj M) (P.obj (unit X))
  let a := actualFunctionalUnitSection t
  rw [← Category.assoc]
  apply section_followed_by_unit _ (P.map t) (unitPullbackIso f).hom
  exact (pull_section_adjoint_at_top q p f h A B
    (comparison f M (unit X)) a).trans (comparison_on_functional f t)

/-- Reading an actual structure-module functional as a dual section and
evaluating it at the original unit returns the same whole map. -/
theorem actualFunctionalUnitSection_unit {X : Scheme.{0}} (t : unit X ⟶ unit X) :
    actualFunctionalUnitSection t ≫ (homUnitIso X (unit X)).hom = t := by
  apply (actualGlobalUnitSectionEquiv (unit X)).injective
  rw [actualGlobalUnitSectionEquiv_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, actualFunctionalUnitSection_atTop, homUnitIso_app]
  rfl

/-- Precomposing a genuine functional transports the actual whole section
of its dual line. -/
theorem actualFunctionalUnitSection_precomp {X : Scheme.{0}} {M N : X.Modules}
    (a : N ⟶ M) (t : M ⟶ unit X) :
    actualFunctionalUnitSection t ≫ mapHom X M (unit X) a (𝟙 _) =
      actualFunctionalUnitSection (a ≫ t) := by
  apply (actualGlobalUnitSectionEquiv (homSheaf X N (unit X))).injective
  simp only [actualGlobalUnitSectionEquiv_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, actualFunctionalUnitSection_atTop]
  let E := SheafOfModules.overFunctor X.ringCatSheaf (⊤ : X.Opens)
  change E.map a ≫ E.map t ≫ E.map (𝟙 (unit X)) = E.map (a ≫ t)
  rw [E.map_id, Category.comp_id, E.map_comp]

set_option maxHeartbeats 1200000 in
-- Both original coefficient modules and the canonical unit are retained.
/-- The actual dual section transports through an original isomorphism of
the pulled ideal or line with its target module. -/
theorem actualFunctionalUnitSection_pullback_transport
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)
    (h : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    {M : X.Modules} {N : Y.Modules} (t : M ⟶ unit X)
    (e : (Scheme.Modules.pullback f).obj M ≅ N) :
    actualMarkedLinePullSection f (actualFunctionalUnitSection t) ≫ comparison f M (unit X) ≫
      (homIso Y e (unitPullbackIso f)).hom =
        actualFunctionalUnitSection (e.inv ≫ pullUnitFunctional f t) := by
  let P := Scheme.Modules.pullback f
  let U := unitPullbackIso f
  let a := mapHom Y (P.obj M) (P.obj (unit X)) (𝟙 _) U.hom
  let b := mapHom Y (P.obj M) (unit Y) e.inv (𝟙 _)
  have hComp : (homIso Y e U).hom = a ≫ b := by
    apply schemeHom_ext_apply
    intro V x
    rw [schemeHom_comp_apply]
    let E := SheafOfModules.overFunctor Y.ringCatSheaf V
    change E.map e.inv ≫ x ≫ E.map U.hom =
      E.map e.inv ≫ (E.map (𝟙 _) ≫ x ≫ E.map U.hom) ≫ E.map (𝟙 _)
    simp only [E.map_id, Category.id_comp, Category.comp_id]
  calc
    _ = (actualMarkedLinePullSection f (actualFunctionalUnitSection t) ≫
        comparison f M (unit X) ≫ a) ≫ b := by
      rw [hComp]
      simp only [Category.assoc]
    _ = actualFunctionalUnitSection (pullUnitFunctional f t) ≫ b :=
      congrArg (· ≫ b) (actualFunctionalUnitSection_pullback_over_affine_ground q p f h t)
    _ = _ := actualFunctionalUnitSection_precomp e.inv (pullUnitFunctional f t)

end WP.AlgebraicGeometry.MarkedCurves
