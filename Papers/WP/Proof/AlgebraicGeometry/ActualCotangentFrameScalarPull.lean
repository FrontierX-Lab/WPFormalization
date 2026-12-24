import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedComplexChartLines
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! Changing an algebraic frame before pullback multiplies the comparison
by exactly the pulled back unit, also at the level of complex points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem unitCoefficient_pull (t : unit Y ⟶ unit Y) :
    unitCoefficient ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map t ≫
      (unitPullbackIso f).hom) = f.appTop (unitCoefficient t) := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction f
  let e := (unitPullbackIso f).hom
  let θ := E.homEquiv (unit Y) (unit X) e
  have hAdj : E.homEquiv (unit Y) (unit X) ((Scheme.Modules.pullback f).map t ≫ e) =
      t ≫ θ := E.homEquiv_naturality_left t e
  have h := unitAdjunction_coefficient f (unit X) (t ≫ θ)
  rw [← hAdj, Equiv.symm_apply_apply, hAdj] at h
  have ht := congrArg (fun b : unit Y ⟶ (Scheme.Modules.pushforward f).obj (unit X) =>
    Scheme.Modules.Hom.app b ⊤ (1 : Γ(Y, ⊤))) h
  change Scheme.Modules.Hom.app ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map t ≫ e)
    ⊤ (f.app ⊤ (1 : Γ(Y, ⊤))) = θ.app ⊤ (unitCoefficient t) at ht
  rw [map_one] at ht
  have he : θ = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  rw [he] at ht
  exact ht

theorem framePullback_scalar {M : Y.Modules} (r t : unit Y ≅ M) :
    (unitIsoCoefficient (framePullback f r ≪≫ (framePullback f t).symm) : Γ(X, ⊤)) =
      f.appTop (unitIsoCoefficient (r ≪≫ t.symm) : Γ(Y, ⊤)) := by
  change unitCoefficient ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map r.hom ≫
    (Scheme.Modules.pullback f).map t.inv ≫ (unitPullbackIso f).hom) = _
  rw [← Functor.map_comp_assoc, unitCoefficient_pull]
  rfl

theorem complexPointEval_comap (x : Spec (CommRingCat.of ℂ) ⟶ X) (r : Γ(Y, ⊤)) :
    complexPointEval x (f.appTop r) = complexPointEval (x ≫ f) r := by
  unfold complexPointEval
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
