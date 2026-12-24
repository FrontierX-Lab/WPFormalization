import Papers.WP.Proof.Geometry.ActualProjectivePositiveCoordinateArrow
import Mathlib.CategoryTheory.NatIso

/-! The actual coordinate arrow gives the unit frame on its original chart. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.ProjectiveConicO1

private theorem actualUnitArrow_over_value {X : Scheme.{0}} {M : X.Modules}
    (s : unit X ⟶ M) (U : X.Opens) :
    unitSectionEquiv X M U (s.over U) =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s.app ⊤ (1 : Γ(X, ⊤))) := by
  let e := globalHomEquiv X (unit X) M
  let q := e.symm s
  have hOver : s.over U = restrict X (unit X) M (show U ≤ ⊤ from le_top) q :=
    (congrArg (fun a : unit X ⟶ M => a.over U) (e.apply_symm_apply s).symm).trans
      (globalHomEquiv_over X (unit X) M q U)
  have hTop : unitSectionEquiv X M ⊤ q = s.app ⊤ (1 : Γ(X, ⊤)) := rfl
  rw [hOver, unitSectionEquiv_restrict, hTop]

private theorem actualThreeChartUnitArrow_overFrame (X : Scheme.{0})
    (U : Fin 3 → X.Opens) (g : ∀ i j, Γ(X, U i ⊓ U j)ˣ)
    (hc : ThreeChartLineSheaf.Cocycle X U g) (i : Fin 3)
    (s : unit X ⟶ ThreeChartLineSheaf.lineSheaf X U g)
    (z : Γ(ThreeChartLineSheaf.lineSheaf X U g, ⊤))
    (hTop : s.app ⊤ (1 : Γ(X, ⊤)) = z)
    (hLocal : ThreeChartLineSheaf.localFrame X U g hc i (U i) le_rfl
      (ThreeChartLineSheaf.restrict X U g le_top z) = 1) :
    s.over (U i) ≫ (ThreeChartLineSheaf.localSheafIso X U g hc i).hom = 𝟙 _ := by
  let M := ThreeChartLineSheaf.lineSheaf X U g
  let c := ThreeChartLineSheaf.localFrame X U g hc i (U i) le_rfl
  apply (unitSectionEquiv X (unit X) (U i)).injective
  simp only [unitSectionEquiv_apply]
  change c (unitSectionEquiv X M (U i) (s.over (U i))) = 1
  rw [actualUnitArrow_over_value, hTop]
  exact hLocal

private theorem actualPullback_map_isIso_of_over {X Y : Scheme.{0}} (U : X.Opens)
    {L M : X.Modules} (s : L ⟶ M) (h : IsIso (s.over U)) (q : Y ⟶ U.toScheme) :
    IsIso ((Scheme.Modules.pullback (q ≫ U.ι)).map s) := by
  let := h
  have hOver : IsIso (((SheafOfModules.overFunctor X.ringCatSheaf U) ⋙
      (Scheme.Modules.overEquiv U).functor).map s) := by
    change IsIso ((Scheme.Modules.overEquiv U).functor.map (s.over U))
    infer_instance
  let : IsIso ((Scheme.Modules.restrictFunctor U.ι).map s) :=
    (NatIso.isIso_map_iff (Scheme.Modules.overFunctorEquiv U) s).mp hOver
  let : IsIso ((Scheme.Modules.pullback U.ι).map s) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) s).mp inferInstance
  have hComp : IsIso (((Scheme.Modules.pullback U.ι) ⋙ (Scheme.Modules.pullback q)).map s) := by
    change IsIso ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback U.ι).map s))
    infer_instance
  exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp q U.ι) s).mp hComp

private theorem actualPullback_map_isIso_of_unitFrame {X Y : Scheme.{0}}
    {M : X.Modules} (U : X.Opens) (s : unit X ⟶ M) (e : M.over U ≅ (unit X).over U)
    (he : s.over U ≫ e.hom = 𝟙 _) (q : Y ⟶ U.toScheme) :
    IsIso ((Scheme.Modules.pullback (q ≫ U.ι)).map s) := by
  let hId : IsIso (𝟙 ((unit X).over U)) := inferInstance
  let : IsIso (s.over U ≫ e.hom) := he.symm ▸ hId
  exact actualPullback_map_isIso_of_over U s (IsIso.of_isIso_comp_right (s.over U) e.hom) q

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G] (x : Fin 3 → A) (hx : ∀ i, x i ∈ G 1)

/-- On the original chart where its coordinate is invertible, the
coordinate arrow gives the actual unit frame of the positive line. -/
theorem actualHomogeneousCoordinateArrow_overFrame (i : Fin 3) :
    (actualHomogeneousCoordinateArrow G x hx i).over (coordinateOpen G x i) ≫
      (ThreeChartLineSheaf.localSheafIso _ _ _ (positiveUnit_cocycle G x hx) i).hom = 𝟙 _ :=
  actualThreeChartUnitArrow_overFrame (Proj G) (coordinateOpen G x) (positiveUnit G x hx)
    (positiveUnit_cocycle G x hx) i (actualHomogeneousCoordinateArrow G x hx i)
    (homogeneousSection G x hx i) (actualHomogeneousCoordinateArrow_value G x hx i)
    ((homogeneousSection_local G x hx i i (coordinateOpen G x i) le_rfl).trans
      (ratioOn_self G x hx (coordinateOpen G x i) i le_rfl))

/-- The original chart's actual coordinate stays a generator after any
actual pullback through that same affine chart. -/
theorem actualHomogeneousCoordinateArrow_pullback_isIso_of_factor (i : Fin 3)
    {Y : Scheme.{0}} (q : Y ⟶ (coordinateOpen G x i).toScheme) :
    IsIso ((Scheme.Modules.pullback (q ≫ (coordinateOpen G x i).ι)).map
      (actualHomogeneousCoordinateArrow G x hx i)) :=
  actualPullback_map_isIso_of_unitFrame (coordinateOpen G x i)
    (actualHomogeneousCoordinateArrow G x hx i)
    (ThreeChartLineSheaf.localSheafIso _ _ _ (positiveUnit_cocycle G x hx) i)
    (actualHomogeneousCoordinateArrow_overFrame G x hx i) q

end WP.Geometry.ProjectiveConicO1
