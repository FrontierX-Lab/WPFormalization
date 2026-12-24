import Papers.WP.Proof.AlgebraicGeometry.ActualAffineHomSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualHomAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalLaurentDual

/-! Actual affine Hom sections into the canonical module give exactly
the ground-linear functionals of the original section modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)
  (M : X.Modules) [M.IsQuasicoherent]

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev U (i : Bool) := f ⁻¹ᵁ O (K := K) i
private abbrev V := f ⁻¹ᵁ W (K := K)
private abbrev A (i : Bool) := Γ(projectiveLine K, O (K := K) i)
private abbrev B (i : Bool) := Γ(X, U f i)
private abbrev C := Γ(projectiveLine K, W (K := K))
private abbrev D := Γ(X, V f)
private abbrev L := LaurentPolynomial K
private abbrev ω := actualCanonicalModuleAtlasLine F

local instance chartAlgebra (i : Bool) : Algebra (A (K := K) i) (B f i) :=
  (f.app (O (K := K) i)).hom.toAlgebra
local instance overlapAlgebra : Algebra (C (K := K)) (D f) :=
  (f.app (W (K := K))).hom.toAlgebra
local instance overlapDualModule : Module (D f) (Module.Dual (C (K := K)) (D f)) :=
  actualFiniteAlgebraDualModule
local instance laurentAlgebra : Algebra (L (K := K)) (D f) :=
  (actualLineOverlapCoefficient f).toAlgebra
local instance chartDualModule (i : Bool) :
    Module (B f i) (Module.Dual (A (K := K) i) (B f i)) :=
  actualFiniteAlgebraDualModule
local instance laurentDualModule : Module (D f) (Module.Dual (L (K := K)) (D f)) :=
  actualFiniteAlgebraDualModule

private abbrev overlapLE (i : Bool) : V f ≤ U f i := f.preimage_mono (by
  change (lineOverlap K).opensRange ≤ _
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right)

private abbrev cover (i : Bool) := ∀ x ∈ U f i,
  ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet

private def originalChartHom (i : Bool) (hC : cover f i) :
    HomSection X M (ω f F) (U f i) ≃
      (Γ(M, U f i) →ₗ[B f i] Module.Dual (A (K := K) i) (B f i)) :=
  (actualAffineHomSectionEquiv M (ω f F)
    ((isAffineOpen_opensRange (linePolynomialChart K i)).preimage f)).toEquiv.trans
      (LinearEquiv.arrowCongr (LinearEquiv.refl (B f i) _)
        (actualCanonicalFiniteDualChartSectionsEquiv f F i hC)).toEquiv

private def originalOverlapHom (i : Bool) (hC : cover f i) :
    HomSection X M (ω f F) (V f) ≃ (Γ(M, V f) →ₗ[D f] Module.Dual (L (K := K)) (D f)) :=
  (actualAffineHomSectionEquiv M (ω f F)
    ((isAffineOpen_opensRange (lineOverlap K)).preimage f)).toEquiv.trans
      (LinearEquiv.arrowCongr (LinearEquiv.refl (D f) _)
        ((actualCanonicalFiniteDualLaurentOverlapEquiv f F i hC).trans
          (actualFiniteProjectiveLineLaurentCoefficientDualEquiv f))).toEquiv

/-- The actual original chart Hom sections identify with linear
functionals of the literal original section module, over the target
affine chart's ring. -/
def actualCanonicalOriginalChartHomEquiv (i : Bool) (hC : cover f i) :
    letI := Module.compHom Γ(M, U f i) (f.app (O (K := K) i)).hom
    HomSection X M (ω f F) (U f i) ≃ Module.Dual (A (K := K) i) Γ(M, U f i) := by
  let : Module (A (K := K) i) Γ(M, U f i) :=
    Module.compHom Γ(M, U f i) (f.app (O (K := K) i)).hom
  let : IsScalarTower (A (K := K) i) (B f i) Γ(M, U f i) := IsScalarTower.of_compHom _ _ _
  exact (originalChartHom f F M i hC).trans
    (actualFiniteAlgebraDualHomEquiv (A (K := K) i) (B f i) Γ(M, U f i)).toEquiv

/-- The actual original overlap Hom sections identify with
Laurent-linear functionals of the literal original section module. -/
def actualCanonicalOriginalOverlapHomEquiv (i : Bool) (hC : cover f i) :
    letI := Module.compHom Γ(M, V f) (actualLineOverlapCoefficient f)
    HomSection X M (ω f F) (V f) ≃ Module.Dual (L (K := K)) Γ(M, V f) := by
  let : Module (L (K := K)) Γ(M, V f) :=
    Module.compHom Γ(M, V f) (actualLineOverlapCoefficient f)
  let : IsScalarTower (L (K := K)) (D f) Γ(M, V f) := IsScalarTower.of_compHom _ _ _
  exact (originalOverlapHom f F M i hC).trans
    (actualFiniteAlgebraDualHomEquiv (L (K := K)) (D f) Γ(M, V f)).toEquiv

theorem actualCanonicalOriginalChartHomEquiv_apply (i : Bool) (hC : cover f i)
    (s : HomSection X M (ω f F) (U f i)) (z : Γ(M, U f i)) :
    actualCanonicalOriginalChartHomEquiv f F M i hC s z =
      actualCanonicalFiniteDualChartSectionsEquiv f F i hC
        (actualHomSectionEvaluation M (ω f F) s z) 1 := rfl

theorem actualCanonicalOriginalOverlapHomEquiv_apply (i : Bool) (hC : cover f i)
    (s : HomSection X M (ω f F) (V f)) (z : Γ(M, V f)) :
    actualCanonicalOriginalOverlapHomEquiv f F M i hC s z =
      actualFiniteProjectiveLineLaurentCoefficientDualEquiv f
        (actualCanonicalFiniteDualLaurentOverlapEquiv f F i hC
          (actualHomSectionEvaluation M (ω f F) s z)) 1 := rfl

private abbrev chartEval (i : Bool) :=
  (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv

/-- Restricting the literal original Hom section evaluates to the
polynomial-to-Laurent image on every original affine section. -/
theorem actualCanonicalOriginalOverlapHomEquiv_restrict (i : Bool) (hC : cover f i)
    (s : HomSection X M (ω f F) (U f i)) (z : Γ(M, U f i)) :
    actualCanonicalOriginalOverlapHomEquiv f F M i hC (restrict X M (ω f F) (overlapLE f i) s)
      (openModuleRestriction M (overlapLE f i) z) =
      lineLaurentPolynomial K i (chartEval (K := K) i
        (actualCanonicalOriginalChartHomEquiv f F M i hC s z)) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  rw [actualCanonicalOriginalOverlapHomEquiv_apply, actualHomSectionEvaluation_restrict,
    actualCanonicalOriginalChartHomEquiv_apply,
    actualCanonicalFiniteDualLaurentOverlapEquiv_restrict]
  have h := actualFiniteProjectiveLineChartDualLaurentRestriction_apply f i
    (actualCanonicalFiniteDualChartSectionsEquiv f F i hC
      (actualHomSectionEvaluation M (ω f F) s z)) 1
  change actualFiniteProjectiveLineChartDualLaurentRestriction f i
    (actualCanonicalFiniteDualChartSectionsEquiv f F i hC
      (actualHomSectionEvaluation M (ω f F) s z)) (1 : D f) = _
  simpa only [map_one] using h

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem scalar_agrees (c : L (K := K)) (l : Module.Dual (L (K := K)) (D f)) :
    actualLineOverlapCoefficient f c • l = c • l := by
  apply LinearMap.ext
  intro x
  rw [actualFiniteAlgebraDualModule_smul_apply]
  change l (algebraMap (L (K := K)) (D f) c * x) = c • l x
  rw [← Algebra.smul_def, map_smul]

/-- On the original overlap the true inverse-coordinate differential
transition multiplies every genuine Hom Laurent evaluation by -t⁻². -/
theorem actualCanonicalOriginalOverlapHomEquiv_coordinateChange
    (hFalse : cover f false) (hTrue : cover f true) (s : HomSection X M (ω f F) (V f)) :
    actualCanonicalOriginalOverlapHomEquiv f F M true hTrue s =
      (-(T (-2) : L (K := K))) • actualCanonicalOriginalOverlapHomEquiv f F M false hFalse s := by
  let : Module (L (K := K)) Γ(M, V f) :=
    Module.compHom Γ(M, V f) (actualLineOverlapCoefficient f)
  apply LinearMap.ext
  intro z
  change actualCanonicalOriginalOverlapHomEquiv f F M true hTrue s z =
    (-(T (-2) : L (K := K))) • actualCanonicalOriginalOverlapHomEquiv f F M false hFalse s z
  rw [actualCanonicalOriginalOverlapHomEquiv_apply, actualCanonicalOriginalOverlapHomEquiv_apply]
  have h := DFunLike.congr_fun
    (actualCanonicalFiniteDualLaurentOverlapEquiv_coordinateChange f F hFalse hTrue)
    (actualHomSectionEvaluation M (ω f F) s z)
  change actualCanonicalFiniteDualLaurentOverlapEquiv f F true hTrue
      (actualHomSectionEvaluation M (ω f F) s z) =
    -(actualLineOverlapCoefficient f (T (-2))) •
      actualCanonicalFiniteDualLaurentOverlapEquiv f F false hFalse
        (actualHomSectionEvaluation M (ω f F) s z) at h
  rw [h, map_smul, ← map_neg (actualLineOverlapCoefficient f), scalar_agrees]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
