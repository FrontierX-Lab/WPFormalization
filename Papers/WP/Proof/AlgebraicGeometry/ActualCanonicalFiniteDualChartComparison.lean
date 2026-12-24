import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicFixedChartCover

/-! The finite-dual comparison is made on the original sheaf sections
and uses only the fixed original affine standard chart action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K} [X.IsSeparated]

private abbrev R (i : Bool) := Γ(projectiveLine K, (linePolynomialChart K i).opensRange)
private abbrev U (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev B (i : Bool) := Γ(X, U (f := f) i)
private abbrev q := f ≫ lineStructureMorphism K
private abbrev hGround {W : X.Opens} (hW : IsAffineOpen W) :=
  actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))

local instance lineChartSourceAlgebra (i : Bool) : Algebra (R (K := K) i) (B (f := f) i) :=
  (f.app (linePolynomialChart K i).opensRange).hom.toAlgebra

local instance lineChartDualModule (i : Bool) :
    Module (B (f := f) i) (Module.Dual (R (K := K) i) (B (f := f) i)) :=
  actualFiniteAlgebraDualModule

/-- Sections on a smaller original affine open act by exact restriction
from the fixed original inverse-image chart. -/
@[instance_reducible]
def actualProjectiveChartAffineSourceAlgebra {i : Bool} {W : X.Opens}
    (h : W ≤ U (f := f) i) : Algebra (B (f := f) i) Γ(X, W) :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

/-- The original affine chart variable in the literal source sections. -/
def actualProjectiveChartAffineSourceCoordinate {i : Bool} {W : X.Opens}
    (h : W ≤ U (f := f) i) : Γ(X, W) := by
  let := actualProjectiveChartAffineSourceAlgebra h
  exact algebraMap (B (f := f) i) Γ(X, W) (actualLineChartCoefficient f i Polynomial.X)

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (q (f := f)) x)
  {W : X.Opens} (hW : IsAffineOpen W) {j : X} (h : W ≤ (F j).originalOpen)

/-- The original fundamental morphism written as an actual section of
the glued canonical line on this common affine subopen. -/
def actualCanonicalModuleAtlasLine_sectionsFundamental :
    letI := hGround (f := f) hW
    Ω[Γ(X, W)⁄K] →ₗ[Γ(X, W)] Γ(actualCanonicalModuleAtlasLine F, W) := by
  let := hGround (f := f) hW
  exact (actualCanonicalModuleAtlasLine_affineSectionEquiv F hW h).symm.toLinearMap.comp
    ((F j).overlapCanonicalLine hW h).fundamental

/-- The fundamental morphism of actual sections is independent of which
original chart frame is used on their common affine subopen. -/
theorem actualCanonicalModuleAtlasLine_sectionsFundamental_compare
    {k : X} (hk : W ≤ (F k).originalOpen) :
    actualCanonicalModuleAtlasLine_sectionsFundamental F hW h =
      actualCanonicalModuleAtlasLine_sectionsFundamental F hW hk := by
  let := hGround (f := f) hW
  let Lj := (F j).overlapCanonicalLine hW h
  let Lk := (F k).overlapCanonicalLine hW hk
  let e := (Lj.compare Lk).val
  let A := actualCanonicalModuleAtlasLine_affineSectionEquiv F hW h
  let B := actualCanonicalModuleAtlasLine_affineSectionEquiv F hW hk
  apply LinearMap.ext
  intro x
  apply B.injective
  change B (A.symm (Lj.fundamental x)) = B (B.symm (Lk.fundamental x))
  rw [← actualCanonicalModuleAtlasLine_affineSectionEquiv_compare F hW h hk,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (Lj.compare Lk).property x

variable [IsFinite f] (C : ActualProjectiveLineMonicPresentation f)
  (hC : W ≤ C.absoluteSourceToOriginal.opensRange)

include hC in
omit [X.IsSeparated] in
/-- Every actual subopen of the monic source lies in the original
inverse image of the same fixed projective-line chart. -/
theorem actualProjectiveMonicSource_le_fixedChart : W ≤ U (f := f) C.chart := by
  have hh : W ≤ f ⁻¹ᵁ C.openSet := hC.trans C.absoluteSourceToOriginal_opensRange.le
  exact hh.trans (f.preimage_mono ((projectiveLine K).basicOpen_le C.coefficient))

omit [X.IsSeparated] in
private theorem fixedChart_restriction_eq :
    C.actualFixedChartAffineSourceAlgebra hC =
      actualProjectiveChartAffineSourceAlgebra
        (actualProjectiveMonicSource_le_fixedChart C hC) := by
  apply Algebra.algebra_ext
  intro a
  change (X.presheaf.map (homOfLE _).op)
      ((X.presheaf.map (homOfLE _).op) a) =
    (X.presheaf.map (homOfLE (actualProjectiveMonicSource_le_fixedChart C hC)).op) a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]

set_option maxHeartbeats 2000000 in
-- Transport only the algebra action equality, which is literal restriction.
-- Compare the original sheaf sections through the affine canonical frame.
/-- On each genuine affine refined open, the actual original canonical
sections compare to the fixed-chart finite dual. The literal original
chart differential is sent to the negative trace. -/
theorem exists_actualCanonicalAtlasSectionsFixedChartDual
    (y : projectiveLine K) (hy : y ∈ C.openSet) :
    letI := hGround (f := f) hW
    letI := actualProjectiveChartAffineSourceAlgebra
      (actualProjectiveMonicSource_le_fixedChart C hC)
    ∃ e : Γ(actualCanonicalModuleAtlasLine F, W) ≃ₗ[Γ(X, W)]
        Γ(X, W) ⊗[B (f := f) C.chart] Module.Dual (R (K := K) C.chart) (B (f := f) C.chart),
      e (actualCanonicalModuleAtlasLine_sectionsFundamental F hW h
        (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate
          (actualProjectiveMonicSource_le_fixedChart C hC)))) =
          -((1 : Γ(X, W)) ⊗ₜ[B (f := f) C.chart]
            Algebra.trace (R (K := K) C.chart) (B (f := f) C.chart)) := by
  let := hGround (f := f) hW
  let P (a : Algebra (B (f := f) C.chart) Γ(X, W)) : Prop :=
    letI := a
    ∃ e : Γ(actualCanonicalModuleAtlasLine F, W) ≃ₗ[Γ(X, W)]
        Γ(X, W) ⊗[B (f := f) C.chart] Module.Dual (R (K := K) C.chart) (B (f := f) C.chart),
      e (actualCanonicalModuleAtlasLine_sectionsFundamental F hW h
        (D K Γ(X, W) (algebraMap (B (f := f) C.chart) Γ(X, W)
          (actualLineChartCoefficient f C.chart Polynomial.X)))) =
          -((1 : Γ(X, W)) ⊗ₜ[B (f := f) C.chart]
            Algebra.trace (R (K := K) C.chart) (B (f := f) C.chart))
  change P (actualProjectiveChartAffineSourceAlgebra
    (actualProjectiveMonicSource_le_fixedChart C hC))
  rw [← fixedChart_restriction_eq C hC]
  let := C.actualFixedChartAffineSourceAlgebra hC
  obtain ⟨e, he⟩ := C.exists_actualAffineCanonicalFrameFixedChartDualComparison hW hC y hy (F j) h
  let a := actualCanonicalModuleAtlasLine_affineSectionEquiv F hW h
  refine ⟨a.trans e, ?_⟩
  change e (a (a.symm (((F j).overlapCanonicalLine hW h).fundamental
    (D K Γ(X, W) (C.actualFixedChartAffineSourceCoordinate hC))))) = _
  rw [LinearEquiv.apply_symm_apply, he]

omit [Flat f] in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 1800000 in
-- The genuine monic trace extends the normalized affine comparison.
/-- A linear comparison from the actual canonical sections to any
framed line is determined by the original standard chart differential
on this actual affine subopen. -/
theorem actualCanonicalAtlasSectionsFixedChartDifferential_ext
    (y : projectiveLine K) (hy : y ∈ C.openSet)
    {N : Type} [AddCommGroup N] [Module Γ(X, W) N]
    (eN : Γ(X, W) ≃ₗ[Γ(X, W)] N) :
    letI := hGround (f := f) hW
    ∀ l r : Γ(actualCanonicalModuleAtlasLine F, W) →ₗ[Γ(X, W)] N,
      let d := actualCanonicalModuleAtlasLine_sectionsFundamental F hW h
        (D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate
          (actualProjectiveMonicSource_le_fixedChart C hC)))
      l d = r d → l = r := by
  let := hGround (f := f) hW
  let := C.absoluteSourceGround
  let := C.actualAffineSourceAlgebra hW hC
  let := C.actualAffineSourceAlgebra_tower hW hC
  let := C.actualAffineSourceAlgebra_etale hW hC
  let P := AdjoinRoot C.absolutePolynomial
  let S := Localization.Away C.polynomialCoefficient
  let := actualFiniteAlgebraDualModule (R := S) (B := P)
  let tr := (1 : Γ(X, W)) ⊗ₜ[P] Algebra.trace S P
  let :=
    actualProjectiveChartAffineSourceAlgebra (actualProjectiveMonicSource_le_fixedChart C hC)
  let A := actualCanonicalModuleAtlasLine_affineSectionEquiv F hW h
  obtain ⟨e, he⟩ := C.exists_actualAffineCanonicalFrameMonicSourceComparison hW hC y hy (F j) h
  let B' := A.trans e
  intro l r d hd
  have hD : B' d = -tr := by
    let z := actualProjectiveChartAffineSourceCoordinate
      (actualProjectiveMonicSource_le_fixedChart C hC)
    have hg : C.actualFixedChartAffineSourceCoordinate hC = z := by
      change (letI := C.actualFixedChartAffineSourceAlgebra hC
        algebraMap (B (f := f) C.chart) Γ(X, W)
          (actualLineChartCoefficient f C.chart Polynomial.X)) = z
      rw [fixedChart_restriction_eq C hC]
      rfl
    change e (A (A.symm (((F j).overlapCanonicalLine hW h).fundamental (D K Γ(X, W) z)))) = _
    rw [LinearEquiv.apply_symm_apply, ← hg, ← C.actualFixedChartAffineSourceCoordinate_eq hW hC]
    let z' := D K Γ(X, W)
      (algebraMap P Γ(X, W)
        (AdjoinRoot.of C.absolutePolynomial (algebraMap K[X] S Polynomial.X)))
    have ht := DFunLike.congr_fun he z'
    change e (((F j).overlapCanonicalLine hW h).fundamental z') =
      actualMonogenicEtaleFundamentalDifferential
        (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic Γ(X, W) z' at ht
    change e (((F j).overlapCanonicalLine hW h).fundamental z') = _
    rw [ht, actualMonogenicEtaleFundamentalDifferential_lineTrace]
  have htrace : B'.symm tr = -d := by
    apply B'.injective
    rw [LinearEquiv.apply_symm_apply, map_neg, hD, neg_neg]
  have heq := actualMonogenicEtaleDualFrame_trace_ext
    (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic
    (C.absoluteEquation_derivative_isRegular y hy) eN
    (l.comp B'.symm.toLinearMap) (r.comp B'.symm.toLinearMap) (by
      change l (B'.symm tr) = r (B'.symm tr)
      rw [htrace, map_neg, map_neg, hd])
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun heq (B' x)
  change l (B'.symm (B' x)) = r (B'.symm (B' x)) at hx
  simpa only [LinearEquiv.symm_apply_apply] using hx

end WP.AlgebraicGeometry.MarkedCurves
