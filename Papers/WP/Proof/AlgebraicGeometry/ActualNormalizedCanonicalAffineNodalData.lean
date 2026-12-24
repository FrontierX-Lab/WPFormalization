import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalBranchAffineDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! An actual affine normalized comparison retains its original
curve frame, conductor equation, and fundamental derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev d := actualNormalizedComponentConductorι q e j

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y) (y : N e j)
private abbrev x₀ := v e j y
private abbrev A := (F (x₀ e j y)).ring
private abbrev R (O : (N e j).affineOpens) := Γ(O.val.toScheme, ⊤)

private abbrev affineOpenMap (O : (N e j).affineOpens) :
    Spec (R e j O) ⟶ N e j :=
  let _ : IsAffine O.val.toScheme := O.property
  O.val.toScheme.isoSpec.inv ≫ O.val.ι

/-- An actual affine neighborhood in the original normalized component
and the exact fundamental-preserving canonical line comparison. -/
structure ActualNormalizedCanonicalAffineNodalData where
  openSet : (N e j).affineOpens
  point_mem : y ∈ openSet.val
  toFrame : Spec (R e j openSet) ⟶ Spec (A q e j F y)
  over_original : affineOpenMap e j openSet ≫ v e j = toFrame ≫ (F (x₀ e j y)).toOriginal
  toNormalizedFrame : Spec (R e j openSet) ⟶ Spec (G y).ring
  over_normalized : affineOpenMap e j openSet = toNormalizedFrame ≫ (G y).toOriginal
  ground : Algebra K (R e j openSet)
  over_ground :
    let _ := ground
    affineOpenMap e j openSet ≫ v e j ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap K (R e j openSet)))
  generator : R e j openSet
  regular : IsRegular generator
  trueIdeal :
    (((d q e j).ker.comap (affineOpenMap e j openSet)).ideal
      ⟨⊤, isAffineOpen_top (Spec (R e j openSet))⟩).map
      (Scheme.ΓSpecIso (R e j openSet)).hom.hom = Ideal.span {generator}
  comparison :
    let _ := ground
    let _ := (F (x₀ e j y)).ground
    let _ := actualAffineMapAlgebra toFrame
    R e j openSet ⊗[A q e j F y] (F (x₀ e j y)).line.coefficientModule ≃ₗ[R e j openSet]
      Ω[R e j openSet⁄K]
  comparison_D :
    let _ := ground
    let _ := (F (x₀ e j y)).ground
    let _ := actualAffineMapAlgebra toFrame
    ∀ f : A q e j F y,
      comparison ((1 : R e j openSet) ⊗ₜ[A q e j F y] (F (x₀ e j y)).line.fundamental (D K _ f)) =
        generator • D K (R e j openSet) (algebraMap (A q e j F y) (R e j openSet) f)

end WP.AlgebraicGeometry.MarkedCurves
