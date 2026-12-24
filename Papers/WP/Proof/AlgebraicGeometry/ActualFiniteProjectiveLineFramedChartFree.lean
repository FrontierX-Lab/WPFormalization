import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineLaurentDifference
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A finite flat projection to the original projective line makes the
sections of an actual source line finite free on each polynomial chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) :=
  (linePolynomialChart K i).opensRange

/-- The polynomial coordinate ring acts through the genuine sheaf map
on the original affine source open. -/
def actualLineChartCoefficient (f : X ⟶ projectiveLine K) (i : Bool) :
    Polynomial K →+* Γ(X, f ⁻¹ᵁ O K i) :=
  ((affineImageSectionsIso (linePolynomialChart K i)).inv ≫ f.app (O K i)).hom

/-- Actual affine sections of any framed line on a finite flat source
are finite free in its two genuine polynomial coordinate charts. -/
theorem actualFiniteFlatProjectiveLine_framedModuleChart_finiteFree
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (V : ι → X.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) (i : Bool) :
    let B := Γ(M, f ⁻¹ᵁ O K i)
    letI := Module.compHom B (actualLineChartCoefficient f i)
    Module.Finite (Polynomial K) B ∧ Module.Free (Polynomial K) B := by
  let U := O K i
  let A := Γ(projectiveLine K, U)
  let B := Γ(M, f ⁻¹ᵁ U)
  let : Algebra (Polynomial K) A :=
    (affineImageSectionsIso (linePolynomialChart K i)).inv.hom.toAlgebra
  let : Module A B := Module.compHom B (f.app U).hom
  let : Module (Polynomial K) B := Module.compHom B (actualLineChartCoefficient f i)
  let : IsScalarTower (Polynomial K) A B :=
    ⟨fun k a x => by
      change (f.app U) (k • a) • x =
        (f.app U) ((affineImageSectionsIso (linePolynomialChart K i)).inv k) •
          ((f.app U) a • x)
      rw [Algebra.smul_def, show algebraMap (Polynomial K) A k =
        (affineImageSectionsIso (linePolynomialChart K i)).inv k from rfl, map_mul, mul_smul]⟩
  let : Module.Finite (Polynomial K) A :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (affineImageSectionsIso (linePolynomialChart K i)).inv).surjective
  let : Module.Flat (Polynomial K) A := by
    change ((affineImageSectionsIso (linePolynomialChart K i)).inv).hom.Flat
    exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (affineImageSectionsIso (linePolynomialChart K i)).inv)
  let : Module.Finite A B := actualFiniteFramedModule_affineSections_finite f M V F hV U
    (isAffineOpen_opensRange (linePolynomialChart K i))
  let : Module.Flat A B := actualFiniteFlatFramedModule_affineSections_flat f M V F hV U
    (isAffineOpen_opensRange (linePolynomialChart K i))
  let : Module.Finite (Polynomial K) B := Module.Finite.trans A B
  let : Module.Flat (Polynomial K) B := Module.Flat.trans (Polynomial K) A B
  exact ⟨inferInstance, inferInstance⟩

end WP.AlgebraicGeometry.ProjectiveH1
