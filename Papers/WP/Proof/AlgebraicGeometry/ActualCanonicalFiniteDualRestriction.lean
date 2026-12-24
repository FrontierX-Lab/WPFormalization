import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSectionFundamentalRestriction
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The original finite-dual comparisons commute with actual smaller
affine subopens of a fixed source chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K}

private abbrev R (i : Bool) := Γ(projectiveLine K, (linePolynomialChart K i).opensRange)
private abbrev U (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev B (i : Bool) := Γ(X, U (f := f) i)
private abbrev ringRes {W V : X.Opens} (k : V ≤ W) := X.presheaf.map (homOfLE k).op

local instance restrictionChartSourceAlgebra (i : Bool) : Algebra (R (K := K) i) (B (f := f) i) :=
  (f.app (linePolynomialChart K i).opensRange).hom.toAlgebra

private abbrev N (i : Bool) := Module.Dual (R (K := K) i) (B (f := f) i)
local instance restrictionChartDualModule (i : Bool) : Module (B (f := f) i) (N (f := f) i) :=
  actualFiniteAlgebraDualModule

variable {i : Bool} {W V : X.Opens} (hW' : W ≤ U (f := f) i) (k : V ≤ W)

private theorem ringRes_comp_apply (a : B (f := f) i) :
    ringRes k (ringRes hW' a) = ringRes (k.trans hW') a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The literal original line variable on the source restricts as an
actual section of the original source structure sheaf. -/
theorem actualProjectiveChartAffineSourceCoordinate_restrict :
    ringRes k (actualProjectiveChartAffineSourceCoordinate hW') =
      actualProjectiveChartAffineSourceCoordinate (k.trans hW') :=
  ringRes_comp_apply hW' k (actualLineChartCoefficient f i Polynomial.X)

private def restrictCoefficient :
    letI := actualProjectiveChartAffineSourceAlgebra hW'
    letI := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
    Γ(X, W) →ₗ[B (f := f) i] Γ(X, V) := by
  let := actualProjectiveChartAffineSourceAlgebra hW'
  let := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
  refine ⟨(ringRes k).hom.toAddMonoidHom, ?_⟩
  intro a b
  change ringRes k (ringRes hW' a * b) = ringRes (k.trans hW') a * ringRes k b
  rw [map_mul]
  exact congrArg (· * ringRes k b) (ringRes_comp_apply hW' k a)

/-- Restriction of the true affine chart dual tensor uses only the
literal original section restriction on its source coefficient. -/
def actualProjectiveChartFiniteDualTensorRestriction :
    letI := actualProjectiveChartAffineSourceAlgebra hW'
    letI := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
    Γ(X, W) ⊗[B (f := f) i] N (f := f) i →ₛₗ[(ringRes k).hom]
      Γ(X, V) ⊗[B (f := f) i] N (f := f) i := by
  let := actualProjectiveChartAffineSourceAlgebra hW'
  let := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
  let t := TensorProduct.map (restrictCoefficient hW' k)
    (LinearMap.id : N (f := f) i →ₗ[B (f := f) i] N (f := f) i)
  refine ⟨t.toAddHom, fun a s => ?_⟩
  change t (a • s) = ringRes k a • t s
  induction s using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul x y =>
    change t ((a * x) ⊗ₜ[B (f := f) i] y) = ringRes k a • t (x ⊗ₜ[B (f := f) i] y)
    dsimp only [t]
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    change ringRes k (a * x) ⊗ₜ[B (f := f) i] y =
      (ringRes k a * ringRes k x) ⊗ₜ[B (f := f) i] y
    rw [map_mul]

/-- The source and coefficient restriction has its exact pure tensor readout. -/
theorem actualProjectiveChartFiniteDualTensorRestriction_tmul
    (a : Γ(X, W)) (z : N (f := f) i) :
    letI := actualProjectiveChartAffineSourceAlgebra hW'
    letI := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
    actualProjectiveChartFiniteDualTensorRestriction hW' k (a ⊗ₜ[B (f := f) i] z) =
      (ringRes k a) ⊗ₜ[B (f := f) i] z := by
  let := actualProjectiveChartAffineSourceAlgebra hW'
  let := actualProjectiveChartAffineSourceAlgebra (k.trans hW')
  change TensorProduct.map (restrictCoefficient hW' k) LinearMap.id
    (a ⊗ₜ[B (f := f) i] z) = _
  rw [TensorProduct.map_tmul]
  rfl

variable [X.IsSeparated] [IsFinite f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (C : ActualProjectiveLineMonicPresentation f) (hC : W ≤ C.absoluteSourceToOriginal.opensRange)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)
  (hW : IsAffineOpen W) (hV : IsAffineOpen V) {j : X} (h : W ≤ (F j).originalOpen)

private abbrev CW := actualProjectiveMonicSource_le_fixedChart C hC
private abbrev CV := k.trans (CW C hC)
private abbrev L := actualCanonicalModuleAtlasLine F
private abbrev A (Z : X.Opens) := Γ(L F, Z)
private abbrev M := actualProjectiveChartFiniteDualTensorRestriction (CW C hC) k
private abbrev Q (Z : X.Opens) (hZ : IsAffineOpen Z) :=
  actualAffineMapAlgebra (hZ.fromSpec ≫ f ≫ lineStructureMorphism K)

set_option maxRecDepth 4600 in
set_option maxHeartbeats 2750000 in
-- Glue the exact section comparison after expressing restriction in the same original frame.
/-- Normalized fixed-chart dual comparisons commute with actual
restriction of original canonical sections to a smaller affine open. -/
theorem actualCanonicalChartFiniteDualRestriction
    (y : projectiveLine K) (hy : y ∈ C.openSet) :
    letI := Q (f := f) W hW
    letI := Q (f := f) V hV
    letI := actualProjectiveChartAffineSourceAlgebra (CW C hC)
    letI := actualProjectiveChartAffineSourceAlgebra (CV k C hC)
    ∀ (eW : A F W ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[B (f := f) C.chart] N (f := f) C.chart)
      (eV : A F V ≃ₗ[Γ(X, V)] Γ(X, V) ⊗[B (f := f) C.chart] N (f := f) C.chart),
      eW (actualCanonicalModuleAtlasLine_sectionsFundamental F hW h
        (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate (CW C hC)))) =
          -((1 : Γ(X, W)) ⊗ₜ[B (f := f) C.chart]
            Algebra.trace (R (K := K) C.chart) (B (f := f) C.chart)) →
      eV (actualCanonicalModuleAtlasLine_sectionsFundamental F hV (k.trans h)
        (D K Γ(X, V) (actualProjectiveChartAffineSourceCoordinate (CV k C hC)))) =
          -((1 : Γ(X, V)) ⊗ₜ[B (f := f) C.chart]
            Algebra.trace (R (K := K) C.chart) (B (f := f) C.chart)) →
      ∀ s : A F W, eV (openModuleRestriction (L F) k s) = M k C hC (eW s) := by
  let := Q (f := f) W hW
  let := Q (f := f) V hV
  let := actualProjectiveChartAffineSourceAlgebra (CW C hC)
  let := actualProjectiveChartAffineSourceAlgebra (CV k C hC)
  intro eW eV hWTrace hVTrace
  let FW := actualCanonicalModuleAtlasLine_sectionFrame F h
  let FV := actualCanonicalModuleAtlasLine_sectionFrame F (k.trans h)
  let dW := actualCanonicalModuleAtlasLine_sectionsFundamental F hW h
    (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate (CW C hC)))
  let dV := actualCanonicalModuleAtlasLine_sectionsFundamental F hV (k.trans h)
    (D K Γ(X, V) (actualProjectiveChartAffineSourceCoordinate (CV k C hC)))
  let v := M k C hC (eW (FW.symm 1))
  let l := (LinearMap.toSpanSingleton Γ(X, V) _ v).comp FV.toLinearMap
  have hl (s : A F W) : l (openModuleRestriction (L F) k s) = M k C hC (eW s) := by
    let a := FW s
    have hb : s = a • FW.symm 1 := by
      rw [← FW.symm.map_smul, smul_eq_mul, mul_one]
      exact (FW.symm_apply_apply s).symm
    change FV (openModuleRestriction (L F) k s) • v = M k C hC (eW s)
    have hs := actualCanonicalModuleAtlasLine_sectionFrame_restrict F h k s
    change FV (openModuleRestriction (L F) k s) = ringRes k a at hs
    rw [hs, show M k C hC (eW s) = M k C hC (eW (a • FW.symm 1)) from
      congrArg (fun x => M k C hC (eW x)) hb,
      map_smul, map_smulₛₗ]
  have hd : openModuleRestriction (L F) k dW = dV := by
    unfold dW dV
    rw [actualCanonicalAtlasSection_fundamental_restrict,
      actualProjectiveChartAffineSourceCoordinate_restrict]
  have ht : l dV = eV dV := calc
    l dV = M k C hC (eW dW) := (congrArg l hd).symm.trans (hl dW)
    _ = eV dV := by
      change eW dW = _ at hWTrace
      change eV dV = _ at hVTrace
      rw [hWTrace, hVTrace, map_neg, actualProjectiveChartFiniteDualTensorRestriction_tmul, map_one]
  let eFrame := FV.symm.trans eV
  have he := actualCanonicalAtlasSectionsFixedChartDifferential_ext
    F hV (k.trans h) C (k.trans hC) y hy eFrame l eV.toLinearMap ht
  intro s
  exact (DFunLike.congr_fun he (openModuleRestriction (L F) k s)).symm.trans (hl s)

end WP.AlgebraicGeometry.MarkedCurves
