import Papers.WP.Proof.AlgebraicGeometry.ActualTransportAffineModuleAdjunction
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleSections

/-! The actual affine-open module section chart, with the same evaluation
on the original opens. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ThreeChartLineSheaf WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

/-- The exact square through the two spectrum presentations of the actual
open and its actual preimage. -/
theorem actualAffineOpenChart_triangle :
    openChartMap f U ≫ hU.isoSpec.hom = hV.isoSpec.hom ≫ Spec.map (f.app U) := by
  have h : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
    simpa only [f.appLE_eq_app] using IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
  have h₀ : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  have h₁ : hV.isoSpec.hom ≫ hV.fromSpec = (f ⁻¹ᵁ U).ι := by
    simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  apply (cancel_mono hU.fromSpec).mp
  calc
    (openChartMap f U ≫ hU.isoSpec.hom) ≫ hU.fromSpec = openChartMap f U ≫ U.ι := by
      rw [Category.assoc,h₀]
    _ = (f ⁻¹ᵁ U).ι ≫ f := openChartMap_triangle f U
    _ = (hV.isoSpec.hom ≫ Spec.map (f.app U)) ≫ hU.fromSpec := by
      rw [Category.assoc,h,← Category.assoc,h₁]

variable (M : X.Modules)
open scoped AlgebraicGeometry

/-- Push the restriction of the actual module to the spectrum of the original
open's actual coefficient ring. -/
def actualAffineOpenChartModule : (Spec Γ(X,U)).Modules :=
  (Scheme.Modules.pushforward hU.isoSpec.hom).obj (M.restrict U.ι)

instance [M.IsQuasicoherent] : (actualAffineOpenChartModule hU M).IsQuasicoherent := by
  let E := actualModulePushforwardEquiv hU.isoSpec
  let j := E.toAdjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction hU.isoSpec.inv)
  let P := ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).obj (M.restrict U.ι))
  let : P.IsQuasicoherent := inferInstance
  let : IsIso (j.inv.app (M.restrict U.ι)) := inferInstance
  exact ⟨⟨(Classical.choice (inferInstance : P.IsQuasicoherent).nonempty_quasicoherentData).ofIsIso
    (j.inv.app (M.restrict U.ι))⟩⟩

/-- Global section evaluation in the affine chart gives the literal module
of sections on the same original affine open, with its original scalars. -/
def actualAffineOpenChartSectionsEquiv :
    (moduleSpecΓFunctor (R := Γ(X,U))).obj (actualAffineOpenChartModule hU M)
      ≃ₗ[Γ(X,U)] Γ(M,U) := by
  let j := moduleTopIso X M U
  refine { j.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro r x
  let A := Γ(X,U)
  let a := hU.isoSpec.hom
  let β := eqToHom U.ι_image_top.symm
  have hs : (Scheme.ΓSpecIso A).inv ≫ a.appTop = U.topIso.inv := by
    rw [hU.isoSpec_hom_appTop, Iso.inv_hom_id_assoc]
  rw [Scheme.Modules.smul_Spec_def]
  change M.presheaf.map β.op
      ((a.appTop ((Scheme.ΓSpecIso A).inv r)) • (show Γ(M.restrict U.ι, ⊤) from x)) = _
  have hr : a.appTop ((Scheme.ΓSpecIso A).inv r) = U.topIso.inv r :=
    ConcreteCategory.congr_hom hs r
  rw [hr]
  change M.presheaf.map β.op
      ((U.ι.appIso ⊤).inv (U.topIso.inv r) • (show Γ(M,U.ι ''ᵁ ⊤) from x)) = _
  rw [Scheme.Opens.ι_appIso, Iso.refl_inv]
  change M.presheaf.map β.op
    ((show Γ(X,U.ι ''ᵁ ⊤) from U.topIso.inv r) • (show Γ(M,U.ι ''ᵁ ⊤) from x)) =
    r • j.hom x
  rw [M.map_smul]
  exact congrArg (fun c : Γ(X,U) => c • j.hom x) (ConcreteCategory.congr_hom U.topIso.inv_hom_id r)

end WP.AlgebraicGeometry.MarkedCurves
