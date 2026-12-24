import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFiniteDualPrincipalGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSectionDerivative

/-! The affine chart comparison takes the full original chart
derivative to the true negative finite-algebra trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace KaehlerDifferential
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x) (i : Bool)

private abbrev targetRing := Γ(projectiveLine K, (linePolynomialChart K i).opensRange)
private abbrev sourceOpen := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev sourceRing := Γ(X, sourceOpen f i)
private abbrev affineChart : IsAffineOpen (sourceOpen f i) :=
  (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f

local instance fixedChartDerivativeSourceAlgebra :
    Algebra (targetRing (K := K) i) (sourceRing f i) :=
  (f.app (linePolynomialChart K i).opensRange).hom.toAlgebra

private abbrev finiteDual := Module.Dual (targetRing (K := K) i) (sourceRing f i)

local instance fixedChartDerivativeDualModule : Module (sourceRing f i) (finiteDual f i) :=
  actualFiniteAlgebraDualModule

variable (hC : ∀ x ∈ sourceOpen f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
    f x ∈ C.val.openSet)

private abbrev localIndex :=
  (a : sourceRing f i) × ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a)
private abbrev localOpen (z : localIndex f F i) := X.basicOpen z.1

include hC in
omit [X.IsSeparated] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem coverage : sourceOpen f i ≤ ⨆ z : localIndex f F i, localOpen f F i z := by
  intro x hx
  obtain ⟨C, hC⟩ := hC x hx
  let V := (F x).originalOpen ⊓ C.val.absoluteSourceToOriginal.opensRange
  have hxV : x ∈ V := ⟨(F x).originalOpen_mem,
    C.val.absoluteSourceToOriginal_opensRange.symm ▸ hC⟩
  obtain ⟨a, ha, hxa⟩ := (affineChart f i).exists_basicOpen_le ⟨x, hxV⟩ hx
  let l : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a) :=
    ⟨x, ha.trans inf_le_left, C.val, C.property, f x, hC, ha.trans inf_le_right⟩
  exact Opens.mem_iSup.mpr ⟨⟨a, l⟩, hxa⟩

set_option maxRecDepth 4300 in
set_option maxHeartbeats 2050000 in
-- Test trace on the true associated-module principal restrictions of the original section.
/-- On the whole fixed original chart, the canonical affine
comparison sends the actual standard coordinate derivative to the
original negative trace of the genuine finite-algebra map. -/
theorem actualCanonicalFiniteDualChartSectionsEquiv_derivative :
    actualCanonicalFiniteDualChartSectionsEquiv f F i hC
      (actualCanonicalAtlasSectionDerivative F (affineChart f i)
        (actualLineChartCoefficient f i Polynomial.X)) =
      -Algebra.trace (targetRing (K := K) i) (sourceRing f i) := by
  let U := sourceOpen f i
  let A := sourceRing f i
  let N := ModuleCat.of A (finiteDual f i)
  let M := actualAffineAssociatedModule (affineChart f i) N
  let E := actualAffineAssociatedModuleTopSectionsEquiv (affineChart f i) N
  let t := actualLineChartCoefficient f i Polynomial.X
  let d := actualCanonicalAtlasSectionDerivative F (affineChart f i) t
  let q := actualCanonicalFiniteDualChartSectionsEquiv f F i hC
  let tr := Algebra.trace (targetRing (K := K) i) (sourceRing f i)
  let S : TopCat.Sheaf AddCommGrpCat X.carrier := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  change q d = -tr
  apply E.injective
  apply S.eq_of_locally_eq' (localOpen f F i) U (fun j => homOfLE (X.basicOpen_le j.1))
    (coverage f F i hC)
  intro j
  let a := j.1
  let W := X.basicOpen a
  let j' := j.2
  let h := X.basicOpen_le a
  let hW := (affineChart f i).basicOpen a
  let := actualProjectiveChartAffineSourceAlgebra h
  let := actualAffineMapAlgebra (hW.fromSpec ≫ f ≫ lineStructureMorphism K)
  let T' := actualAffineAssociatedModulePrincipalSectionsEquiv (affineChart f i) N a
  have hz := actualCanonicalFiniteDualChartSectionsEquiv_restrict f F i hC a j' d
  have hd := actualCanonicalAtlasSectionDerivative_restrict F (affineChart f i) hW h j'.leFrame t
  have ht := j'.comparison_trace hW
  change j'.comparison hW
    (actualCanonicalModuleAtlasLine_sectionsFundamental F hW j'.leFrame
      (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate h))) =
    -((1 : Γ(X, W)) ⊗ₜ[A] tr) at ht
  change j'.comparison hW (openModuleRestriction (actualCanonicalModuleAtlasLine F) h d) =
    (1 : Γ(X, W)) ⊗ₜ[A] q d at hz
  rw [hd] at hz
  change j'.comparison hW
    (actualCanonicalModuleAtlasLine_sectionsFundamental F hW j'.leFrame
      (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate h))) =
    (1 : Γ(X, W)) ⊗ₜ[A] q d at hz
  rw [ht] at hz
  change openModuleRestriction M h (E (q d)) = openModuleRestriction M h (E (-tr))
  rw [actualAffineAssociatedModuleTopSectionsEquiv_restrict,
    actualAffineAssociatedModuleTopSectionsEquiv_restrict,
    TensorProduct.tmul_neg, ← hz]

end WP.AlgebraicGeometry.MarkedCurves
