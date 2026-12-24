import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGenerator

/-! Pulling a unit-source section along the identity uses the canonical identity constraint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

theorem unit_id (X : Scheme.{0}) :
    (unitPullbackIso (𝟙 X)).inv = (Scheme.Modules.pullbackId X).inv.app (unit X) := by
  let P := Scheme.Modules.pullback (𝟙 X)
  let D := Scheme.Modules.pullbackId X
  let e := unitPullbackIso (𝟙 X)
  have h : (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).hom.app (unit X) =
      D.hom.app (P.obj (unit X)) := by
    have he := congr_arg Iso.hom
      (SheafOfModules.pullback_comp_id.{0} (Scheme.Hom.toRingCatSheafHom (𝟙 X)))
    exact congrArg (fun a => a.app (unit X)) he
  have ht : P.map e.inv ≫ D.hom.app (P.obj (unit X)) = D.hom.app (unit X) ≫ e.inv :=
    D.hom.naturality e.inv
  have he : e.inv ≫ P.map e.inv ≫ (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).hom.app
      (unit X) = e.inv := unitPullback_inv_comp (𝟙 X) (𝟙 X)
  rw [h, ht, ← Category.assoc] at he
  apply (cancel_mono (D.hom.app (unit X))).mp
  apply (cancel_mono e.inv).mp
  rw [Iso.inv_hom_id_app]
  exact he.trans (Category.id_comp e.inv).symm

theorem frame_id {X : Scheme.{0}} {M : X.Modules} (r : unit X ≅ M) :
    (framePullback (𝟙 X) r).hom = r.hom ≫ (Scheme.Modules.pullbackId X).inv.app M := by
  change (unitPullbackIso (𝟙 X)).inv ≫ (Scheme.Modules.pullback (𝟙 X)).map r.hom = _
  rw [unit_id]
  exact ((Scheme.Modules.pullbackId X).inv.naturality r.hom).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
