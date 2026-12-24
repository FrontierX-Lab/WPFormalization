import Papers.WP.Proof.Geometry.Node.GeneralFibreZComparison
import Papers.WP.Proof.Geometry.Node.ScalarFibreRelativeDimension
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! Classification and connectedness for every actual field-point fibre of
the original family, and consequently genuine geometric connectedness. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreGlobal
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.GeneralFibreGlobal
universe u

section ScalarZero
variable (L : Type u) [Field L] (c : L) (h0 : c = 0)

def scalarConicIso : ProjectiveScalarFibre.Fibre L c ≅ ProjectiveNode.conic L :=
  h0.symm ▸ (ScalarFibreGeometry.conicScalarZeroIso L).symm

@[reassoc] theorem scalarConicIso_inv_total : (scalarConicIso L c h0).inv ≫
    ProjectiveScalarFibre.toTotal L c = ProjectiveZeroFiber.specializationMorphism L := by
  subst c
  exact ScalarFibreGeometry.conicScalarZeroIso_fst L
@[reassoc] theorem scalarConicIso_inv_ground : (scalarConicIso L c h0).inv ≫
    ProjectiveScalarFibre.structureMorphism L c = ProjectiveNode.structureMorphism L := by
  subst c
  exact ScalarFibreGeometry.conicScalarZeroIso_snd L
end ScalarZero

variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

def zeroFibreIso (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    GeneralFieldFibre.Fibre K L ρ ≅ ProjectiveNode.conic L :=
  fibreIso K L ρ ≪≫ scalarConicIso L _ h0

@[reassoc] theorem zeroFibreIso_inv_total (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    (zeroFibreIso K L ρ h0).inv ≫ GeneralFieldFibre.toTotal K L ρ =
      ProjectiveZeroFiber.specializationMorphism L ≫ totalMap K L ρ := by
  rw [zeroFibreIso, Iso.trans_inv, Category.assoc, fibreIso_inv_total,
    scalarConicIso_inv_total_assoc]
@[reassoc] theorem zeroFibreIso_inv_ground (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    (zeroFibreIso K L ρ h0).inv ≫ GeneralFieldFibre.structureMorphism K L ρ =
      ProjectiveNode.structureMorphism L := by
  rw [zeroFibreIso, Iso.trans_inv, Category.assoc, fibreIso_inv_ground, scalarConicIso_inv_ground]
@[reassoc] theorem zeroFibreIso_inv_K (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    (zeroFibreIso K L ρ h0).inv ≫ GeneralFieldFibre.toTotal K L ρ ≫
      ProjectiveSmoothing.groundMorphism K = ProjectiveNode.structureMorphism L ≫
        Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, zeroFibreIso_inv_ground_assoc]

def nonzeroFibreIso (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    GeneralFieldFibre.Fibre K L ρ ≅ ProjectiveNodeComponents.projectiveLine L :=
  fibreIso K L ρ ≪≫ NonzeroProjectiveLine.fibreIso L _ hc

@[reassoc] theorem nonzeroFibreIso_inv_total (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    (nonzeroFibreIso K L ρ hc).inv ≫ GeneralFieldFibre.toTotal K L ρ =
      NonzeroProjectiveLine.parameterization L _ hc ≫ totalMap K L ρ := by
  rw [nonzeroFibreIso, Iso.trans_inv, Category.assoc, fibreIso_inv_total]
  rfl
@[reassoc] theorem nonzeroFibreIso_inv_ground (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    (nonzeroFibreIso K L ρ hc).inv ≫ GeneralFieldFibre.structureMorphism K L ρ =
      NonzeroProjectiveLine.lineStructureMorphism L := by
  rw [nonzeroFibreIso, Iso.trans_inv, Category.assoc, fibreIso_inv_ground,
    NonzeroProjectiveLine.fibreIso_inv_ground]
@[reassoc] theorem nonzeroFibreIso_inv_K (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    (nonzeroFibreIso K L ρ hc).inv ≫ GeneralFieldFibre.toTotal K L ρ ≫
      ProjectiveSmoothing.groundMorphism K = NonzeroProjectiveLine.lineStructureMorphism L ≫
        Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, nonzeroFibreIso_inv_ground_assoc]

theorem fibre_connected : ConnectedSpace (GeneralFieldFibre.Fibre K L ρ) := by
  let : ConnectedSpace (ProjectiveScalarFibre.Fibre L (GeneralFieldFibre.scalarValue K L ρ)) :=
    ScalarFibreGeometry.scalarFibre_connected L _
  exact (fibreIso K L ρ).inv.homeomorph.connectedSpace_iff.mp inferInstance

theorem nonzero_integral (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    IsIntegral (GeneralFieldFibre.Fibre K L ρ) := by
  let : IsIntegral (ProjectiveScalarFibre.Fibre L (GeneralFieldFibre.scalarValue K L ρ)) :=
    ScalarFibreGeometry.nonzero_integral L _ hc
  exact IsIntegral.of_isIso (fibreIso K L ρ).inv

theorem nonzero_irreducible (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    IrreducibleSpace (GeneralFieldFibre.Fibre K L ρ) := by
  let : IsIntegral (GeneralFieldFibre.Fibre K L ρ) := nonzero_integral K L ρ hc
  infer_instance

theorem nonzero_reduced (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    IsReduced (GeneralFieldFibre.Fibre K L ρ) := by
  let : IsIntegral (GeneralFieldFibre.Fibre K L ρ) := nonzero_integral K L ρ hc
  infer_instance

theorem nonzero_relativeDimension_one (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    SmoothOfRelativeDimension 1 (GeneralFieldFibre.structureMorphism K L ρ) := by
  have h := HasRingHomProperty.comp_of_isOpenImmersion
    (P := @SmoothOfRelativeDimension 1) (fibreIso K L ρ).hom
      (ProjectiveScalarFibre.structureMorphism L (GeneralFieldFibre.scalarValue K L ρ))
        (ScalarFibreGeometry.nonzero_relativeDimension_one L _ hc)
  simpa only [fibreIso_hom_ground] using h

theorem geometricallyConnected : GeometricallyConnected (ProjectiveSmoothing.structureMorphism K) := by
  constructor
  refine (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := fun X : Scheme.{u} => ConnectedSpace X)
      (f := ProjectiveSmoothing.structureMorphism K)).mpr ?_
  intro E _ y
  let σ : Polynomial K →+* E := (Spec.preimage y).hom
  have h : GeneralFieldFibre.fieldPoint K E σ = y := Spec.map_preimage y
  let e : GeneralFieldFibre.Fibre K E σ ≅
      pullback (ProjectiveSmoothing.structureMorphism K) y := pullback.congrHom rfl h
  let : ConnectedSpace (GeneralFieldFibre.Fibre K E σ) := fibre_connected K E σ
  exact e.hom.homeomorph.connectedSpace_iff.mp inferInstance

theorem residueFibre_connected (x : Spec (CommRingCat.of (Polynomial K))) :
    ConnectedSpace ((ProjectiveSmoothing.structureMorphism K).fiber x) := by
  let : GeometricallyConnected (ProjectiveSmoothing.structureMorphism K) := geometricallyConnected K
  infer_instance

theorem residueFibre_geometricallyConnected (x : Spec (CommRingCat.of (Polynomial K))) :
    GeometricallyConnected ((ProjectiveSmoothing.structureMorphism K).fiberToSpecResidueField x) :=
  (GeometricallyConnected.iff_geometricallyConnected_fiber _).mp (geometricallyConnected K) x

theorem complex_geometricallyConnected :
    GeometricallyConnected (ProjectiveSmoothing.structureMorphism ℂ) := geometricallyConnected ℂ

end WP.Geometry.GeneralFibreGlobal
