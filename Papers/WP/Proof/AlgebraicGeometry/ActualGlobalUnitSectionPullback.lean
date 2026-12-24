import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! The canonical scalar-extension map of genuine global sections agrees
with pulling back the whole original unit-source morphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

/-- Evaluate or construct the actual unit-source morphism of a genuine
section on the whole original scheme. -/
def actualGlobalUnitSectionEquiv {X : Scheme.{0}} (M : X.Modules) :
    (unit X ⟶ M) ≃ Γ(M, ⊤) := by
  refine M.unitHomEquiv.trans ?_
  refine
    { toFun := fun s => s.val (op ⊤)
      invFun := fun s => M.val.sectionsMk (fun U => M.val.map (homOfLE le_top).op s) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro U V f
    change M.presheaf.map f (M.presheaf.map _ s) = M.presheaf.map _ s
    rw [← M.presheaf.map_comp_apply]
    exact congrArg (fun j => M.presheaf.map j s) (Subsingleton.elim _ _)
  · intro s
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (homOfLE le_top).op
  · intro s
    have h : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    change M.val.map (homOfLE le_top).op s = s
    rw [h]
    exact ConcreteCategory.congr_hom (M.val.map_id (op (⊤ : X.Opens))) s

@[simp] theorem actualGlobalUnitSectionEquiv_apply {X : Scheme.{0}} (M : X.Modules)
    (t : unit X ⟶ M) :
    actualGlobalUnitSectionEquiv M t = Scheme.Modules.Hom.app t ⊤ (1 : Γ(X, ⊤)) := rfl

set_option maxHeartbeats 850000 in
-- All maps are the actual unit of the original module pullback adjunction.
/-- Pulling back the whole original section morphism reads exactly the
previously fixed ground section comparison on true global sections. -/
theorem actualGlobalUnitSectionEquiv_pullback
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    (t : unit X ⟶ M) :
    actualGlobalUnitSectionEquiv N
      ((unitPullbackIso g).inv ≫ (Scheme.Modules.pullback g).map t ≫ e) =
        actualGroundPullbackSection q p g h M N e ⊤ (actualGlobalUnitSectionEquiv M t) := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction g
  let θ := E.homEquiv M N e
  have hAdj : E.homEquiv (unit X) N ((Scheme.Modules.pullback g).map t ≫ e) = t ≫ θ :=
    E.homEquiv_naturality_left t e
  have ht := unitAdjunction_coefficient g N (t ≫ θ)
  rw [← hAdj, Equiv.symm_apply_apply, hAdj] at ht
  have hTop := congrArg (fun a : unit X ⟶ (Scheme.Modules.pushforward g).obj N =>
    Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤))) ht
  change Scheme.Modules.Hom.app ((unitPullbackIso g).inv ≫ (Scheme.Modules.pullback g).map t ≫ e)
      ⊤ (g.app ⊤ (1 : Γ(X, ⊤))) = θ.app ⊤ (Scheme.Modules.Hom.app t ⊤ (1 : Γ(X, ⊤))) at hTop
  rw [map_one] at hTop
  exact hTop

/-- A section lift of the original affine comparison is a lift of the entire
actual unit-source morphism of the Cartesian line. -/
theorem exists_actualGlobalUnitSectionLift
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    (hSurj : Function.Surjective (actualGroundPullbackSection q p g h M N e ⊤))
    (u : unit Y ⟶ N) :
    ∃ t : unit X ⟶ M, (unitPullbackIso g).inv ≫ (Scheme.Modules.pullback g).map t ≫ e = u := by
  obtain ⟨s,hs⟩ := hSurj (actualGlobalUnitSectionEquiv N u)
  refine ⟨(actualGlobalUnitSectionEquiv M).symm s, (actualGlobalUnitSectionEquiv N).injective ?_⟩
  rw [actualGlobalUnitSectionEquiv_pullback q p g h M N e, Equiv.apply_symm_apply, hs]

end WP.AlgebraicGeometry.MarkedCurves
