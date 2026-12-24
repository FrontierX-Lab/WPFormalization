import Papers.WP.Proof.Geometry.Node.ProjectiveNodalConicConnected
import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroFibreIso

/-! Connectedness of every literal K-scalar fibre of the fixed proper smoothing.
The zero scalar comparison keeps both original pullback projections and K. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ScalarFibreGeometry
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveScalarFibre WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

theorem scalarZeroPoint_eq : ProjectiveScalarFibre.scalarPoint K 0 =
    ProjectiveZeroFiber.zeroPoint K := by
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K) (C a) = NodeAlgebra.atOrigin K (C a)
    rw [Polynomial.aeval_C]
    exact ((NodeAlgebra.atOrigin K).commutes a).symm
  · change (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K) X = NodeAlgebra.atOrigin K X
    rw [Polynomial.aeval_X]
    simp [NodeAlgebra.atOrigin]

/-- Equality of base maps induces the canonical iso of the literal pullbacks. -/
def scalarZeroOriginIso : ProjectiveScalarFibre.Fibre K 0 ≅ ProjectiveZeroFiber.ZeroFiber K :=
  pullback.congrHom rfl (scalarZeroPoint_eq K)

@[reassoc] theorem scalarZeroOriginIso_hom_fst : (scalarZeroOriginIso K).hom ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) =
      ProjectiveScalarFibre.toTotal K 0 := by
  simp only [scalarZeroOriginIso, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id,
    ProjectiveScalarFibre.toTotal]

@[reassoc] theorem scalarZeroOriginIso_hom_snd : (scalarZeroOriginIso K).hom ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) =
      ProjectiveScalarFibre.structureMorphism K 0 := by
  simp only [scalarZeroOriginIso, pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id,
    ProjectiveScalarFibre.structureMorphism]

@[reassoc] theorem scalarZeroOriginIso_inv_fst : (scalarZeroOriginIso K).inv ≫
    ProjectiveScalarFibre.toTotal K 0 =
      pullback.fst (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) := by
  simp only [scalarZeroOriginIso, pullback.congrHom_inv, ProjectiveScalarFibre.toTotal,
    pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc] theorem scalarZeroOriginIso_inv_snd : (scalarZeroOriginIso K).inv ≫
    ProjectiveScalarFibre.structureMorphism K 0 =
      pullback.snd (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) := by
  simp only [scalarZeroOriginIso, pullback.congrHom_inv, ProjectiveScalarFibre.structureMorphism,
    pullback.map, pullback.lift_snd, Category.comp_id]

/-- The original conic, the original zero-fibre iso, and equality of scalar maps. -/
def conicScalarZeroIso : ProjectiveNode.conic K ≅ ProjectiveScalarFibre.Fibre K 0 :=
  ProjectiveZeroFiber.zeroFibreIso K ≪≫ (scalarZeroOriginIso K).symm

@[reassoc] theorem conicScalarZeroIso_fst : (conicScalarZeroIso K).hom ≫
    ProjectiveScalarFibre.toTotal K 0 = ProjectiveZeroFiber.specializationMorphism K := by
  rw [conicScalarZeroIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    scalarZeroOriginIso_inv_fst]
  exact ProjectiveZeroFiber.zeroFibreIso_hom_fst K

@[reassoc] theorem conicScalarZeroIso_snd : (conicScalarZeroIso K).hom ≫
    ProjectiveScalarFibre.structureMorphism K 0 = ProjectiveNode.structureMorphism K := by
  rw [conicScalarZeroIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    scalarZeroOriginIso_inv_snd]
  exact ProjectiveZeroFiber.zeroFibreIso_hom_snd K

@[reassoc] theorem conicScalarZeroIso_ground : (conicScalarZeroIso K).hom ≫
    ProjectiveScalarFibre.toTotal K 0 ≫ ProjectiveSmoothing.groundMorphism K =
      ProjectiveNode.structureMorphism K := by
  rw [ProjectiveScalarFibre.ground_square, conicScalarZeroIso_snd]

theorem scalarZero_connected : ConnectedSpace (ProjectiveScalarFibre.Fibre K 0) := by
  let : ConnectedSpace (ProjectiveNode.conic K) := ProjectiveNodalGeometry.conic_connected K
  exact (conicScalarZeroIso K).hom.homeomorph.connectedSpace_iff.mp inferInstance

variable (c : K) (hc : c ≠ 0)

include hc in
theorem nonzero_integral : IsIntegral (ProjectiveScalarFibre.Fibre K c) := by
  let : IsIntegral (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_integral K
  exact IsIntegral.of_isIso (NonzeroProjectiveLine.fibreIso K c hc).inv

include hc in
theorem nonzero_irreducible : IrreducibleSpace (ProjectiveScalarFibre.Fibre K c) := by
  let : IsIntegral (ProjectiveScalarFibre.Fibre K c) := nonzero_integral K c hc
  infer_instance

include hc in
theorem nonzero_reduced : IsReduced (ProjectiveScalarFibre.Fibre K c) := by
  let : IsIntegral (ProjectiveScalarFibre.Fibre K c) := nonzero_integral K c hc
  infer_instance

theorem scalarFibre_connected : ConnectedSpace (ProjectiveScalarFibre.Fibre K c) := by
  by_cases h : c = 0
  · subst c
    exact scalarZero_connected K
  · let : IsIntegral (ProjectiveScalarFibre.Fibre K c) := nonzero_integral K c h
    infer_instance

theorem complexScalarFibre_connected (c : ℂ) : ConnectedSpace (ProjectiveScalarFibre.Fibre ℂ c) :=
  scalarFibre_connected ℂ c

theorem complexNonzero_integral (c : ℂ) (hc : c ≠ 0) : IsIntegral (ProjectiveScalarFibre.Fibre ℂ c) :=
  nonzero_integral ℂ c hc

end WP.Geometry.ScalarFibreGeometry
