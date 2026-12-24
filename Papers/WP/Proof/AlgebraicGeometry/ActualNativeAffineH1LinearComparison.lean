import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1Comparison
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! Finite affine Čech comparison with the original structural scalar action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.CurveGenus

open AffineH1 ProjectiveH1
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- Native structure-sheaf cohomology with the actual affine ground ring action. -/
def nativeAffineStructureCohomology (q : X ⟶ Spec (CommRingCat.of R)) (n : ℕ) : ModuleCat.{u} R :=
  letI := structureHasExt X
  letI : Module R ((structureAb X).H n) :=
    cohomologyModule (structureModuleSheaf X (affineGroundConstantsTop q).hom) n
  ModuleCat.of R ((structureAb X).H n)

end WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.AffineH1

open ProjectiveH1 CurveGenus WP.Geometry

universe u
variable {X : Scheme.{u}} {K : Type u} [CommRing K] {n : ℕ}

/-- For an actual finite affine cover, the Čech group with the original
coefficients computes native structure sheaf H¹ with its original action. -/
def finiteAffineCoverCechEquivAffineStructureH1
    (q : X ⟶ Spec (CommRingCat.of K)) (R : Fin n → CommRingCat.{u}) (f : ∀ j, Spec (R j) ⟶ X)
    [∀ j, IsOpenImmersion (f j)] (hcover : (⨆ j, (f j).opensRange) = ⊤) :
    OpenCoverLinearCechH1 (structureModuleSheaf X (affineGroundConstantsTop q).hom)
      (fun j => (f j).opensRange) ≃ₗ[K] nativeAffineStructureCohomology q 1 := by
  letI := structureHasExt X
  let F := structureModuleSheaf X (affineGroundConstantsTop q).hom
  let U := fun j => (f j).opensRange
  let e := openCoverLinearCechH1AddEquiv F U
  let d := finiteAffineCoverCechAddEquivStructureH1 R f hcover
  refine { __ := e.trans d, map_smul' := ?_ }
  intro a x
  change d (e (a • x)) = Sheaf.H.map (coefficientAction F a) 1 (d (e x))
  rw [openCoverLinearCechH1AddEquiv_smul F U a x]
  exact finiteAffineCoverCechAddEquivStructureH1_naturality
    R f hcover (coefficientAction F a) (e x)

end WP.AlgebraicGeometry.AffineH1
