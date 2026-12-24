import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicPrincipalCompatibility
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineDualOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualRingEquiv
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAffineNodeCechFrame

/-! On each actual affine canonical/monic intersection, the native
canonical line compares to the finite dual of its fixed original
standard projective-line chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K}
  [IsFinite f] [Flat f] (C : ActualProjectiveLineMonicPresentation f)

private abbrev j := linePolynomialChart K C.chart
private abbrev U := (j C).opensRange
private abbrev R := Γ(projectiveLine K, U C)
private abbrev B := Γ(X, f ⁻¹ᵁ U C)
private abbrev S := Localization.Away C.polynomialCoefficient
private abbrev T := Γ(projectiveLine K, C.openSet)
private abbrev B₀ := Γ(X, f ⁻¹ᵁ C.openSet)
private abbrev P₀ := AdjoinRoot C.absolutePolynomial
private abbrev q := f ≫ lineStructureMorphism K
private abbrev H := C.absoluteSourceToOriginal.opensRange

local instance fixedChartSourceGround : Algebra (R C) (B C) := (f.app (U C)).hom.toAlgebra
local instance monicActualSourceGround : Algebra (T C) (B₀ C) := (f.app C.openSet).hom.toAlgebra
local instance monicChartRestriction : Algebra (B C) (B₀ C) :=
  (X.presheaf.map (homOfLE (f.preimage_mono
    ((projectiveLine K).basicOpen_le C.coefficient))).op).hom.toAlgebra
local instance monicSourceDual : Module (B₀ C) (Module.Dual (T C) (B₀ C)) :=
  actualFiniteAlgebraDualModule
local instance fixedChartDual : Module (B C) (Module.Dual (R C) (B C)) :=
  actualFiniteAlgebraDualModule

variable {W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ H C)

private abbrev groundW := actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))

/-- Original source functions on the fixed chart act through their
literal restriction through the original principal open. -/
@[instance_reducible]
def actualFixedChartAffineSourceAlgebra : Algebra (B C) Γ(X, W) := by
  let := C.actualAffineSourceRestrictionAlgebra h
  exact ((algebraMap (B₀ C) Γ(X, W)).comp (algebraMap (B C) (B₀ C))).toAlgebra

/-- The actual polynomial variable on the fixed original chart,
restricted to the actual affine subopen of the source. -/
def actualFixedChartAffineSourceCoordinate : Γ(X, W) := by
  let := C.actualFixedChartAffineSourceAlgebra h
  exact algebraMap (B C) Γ(X, W) (actualLineChartCoefficient f C.chart Polynomial.X)

omit [Flat f] in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1150000 in
-- Follow the original coordinate through the two algebra maps and the original restriction.
/-- The original line variable in the monic chart equals the literal
original fixed chart coordinate after actual source restriction. -/
theorem actualFixedChartAffineSourceCoordinate_eq :
    letI := C.actualAffineSourceAlgebra hW h
    algebraMap (P₀ C) Γ(X, W)
      (AdjoinRoot.of C.absolutePolynomial (algebraMap K[X] (S C) Polynomial.X)) =
      C.actualFixedChartAffineSourceCoordinate h := by
  let := C.absoluteSourceGround
  let := C.actualAffineSourceAlgebra hW h
  let := C.actualAffineSourceRestrictionAlgebra h
  let := C.actualFixedChartAffineSourceAlgebra h
  let g := (affineImageSectionsIso (j C)).inv (Polynomial.X : K[X])
  let i := homOfLE ((projectiveLine K).basicOpen_le C.coefficient)
  have hNat := ConcreteCategory.congr_hom (f.naturality i.op) g
  change f.app C.openSet ((projectiveLine K).presheaf.map i.op g) =
    algebraMap (B C) (B₀ C) (f.app (U C) g) at hNat
  rw [C.actualAffineSourceAlgebra_absoluteSourceGroundRestriction hW h]
  change algebraMap (B₀ C) Γ(X, W)
    (C.absoluteGroundComparison (algebraMap (S C) (P₀ C) (algebraMap K[X] (S C) Polynomial.X))) =
    algebraMap (B₀ C) Γ(X, W) (algebraMap (B C) (B₀ C) (f.app (U C) g))
  rw [C.absolutePrincipalCoefficient_source, C.absolutePrincipalCoefficient_polynomial]
  exact congrArg (algebraMap (B₀ C) Γ(X, W)) hNat

variable [CharZero K] [AlgebraicGeometry.IsReduced X]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2650000 in
-- Compose the actual affine comparison with both source-compatible trace transports.
/-- The actual restricted canonical frame identifies with the finite
dual of its fixed original standard line chart, with the original
coordinate differential equal to the genuine negative trace. -/
theorem exists_actualAffineCanonicalFrameFixedChartDualComparison
    (y : projectiveLine K) (hy : y ∈ C.openSet)
    {x : X} (F : ActualRelativeCanonicalModuleFrame (q (f := f)) x) (i : W ≤ F.originalOpen) :
    letI := groundW (f := f) hW
    letI := C.actualFixedChartAffineSourceAlgebra h
    ∃ e : (F.overlapCanonicalLine hW i).coefficientModule
        ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[B C] Module.Dual (R C) (B C),
      e ((F.overlapCanonicalLine hW i).fundamental
        (D K Γ(X, W) (C.actualFixedChartAffineSourceCoordinate h))) =
          -((1 : Γ(X, W)) ⊗ₜ[B C] Algebra.trace (R C) (B C)) := by
  let := groundW (f := f) hW
  let := C.absoluteSourceGround
  let := C.actualAffineSourceAlgebra hW h
  let := C.actualAffineSourceAlgebra_tower hW h
  let := C.actualAffineSourceAlgebra_etale hW h
  let := C.actualAffineSourceRestrictionAlgebra h
  let := C.actualFixedChartAffineSourceAlgebra h
  let : IsScalarTower (B C) (B₀ C) Γ(X, W) := IsScalarTower.of_algebraMap_eq' rfl
  let := actualFiniteAlgebraDualModule (R := S C) (B := P₀ C)
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f C.chart).1
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f C.chart).2
  obtain ⟨e, he⟩ := C.exists_actualAffineCanonicalFrameMonicSourceComparison hW h y hy F i
  let p := C.absolutePrincipalCoefficientEquiv
  let b := C.absoluteGroundComparison.toRingEquiv
  let HB := C.absolutePrincipalCoefficient_source
  let HW := C.actualAffineSourceAlgebra_absoluteSourceGroundRestriction hW h
  let e₁ := actualFiniteAlgebraDualRingEquivPullback p b HB Γ(X, W) HW
  let e₂ : B₀ C ⊗[B C] Module.Dual (R C) (B C) ≃ₗ[B₀ C] Module.Dual (T C) (B₀ C) :=
    actualFinitePrincipalOpenDualSectionsEquiv f (U C)
      (isAffineOpen_opensRange (j C)) C.coefficient
  let e₃ := TensorProduct.AlgebraTensorModule.congr (R := B₀ C)
    (LinearEquiv.refl Γ(X, W) Γ(X, W)) e₂.symm
  let e₄ := TensorProduct.AlgebraTensorModule.cancelBaseChange (B C) (B₀ C)
    Γ(X, W) Γ(X, W) (Module.Dual (R C) (B C))
  refine ⟨e ≪≫ₗ e₁ ≪≫ₗ e₃ ≪≫ₗ e₄, ?_⟩
  let z := D K Γ(X, W) (C.actualFixedChartAffineSourceCoordinate h)
  have hE0 := DFunLike.congr_fun he z
  change e ((F.overlapCanonicalLine hW i).fundamental z) =
    actualMonogenicEtaleFundamentalDifferential
      (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic Γ(X, W) z at hE0
  have hE1 := actualMonogenicEtaleFundamentalDifferential_lineTrace
    (C := Γ(X, W)) (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic
  change e₄ (e₃ (e₁ (e ((F.overlapCanonicalLine hW i).fundamental z)))) = _
  rw [hE0]
  unfold z
  rw [← C.actualFixedChartAffineSourceCoordinate_eq hW h, hE1,
    map_neg, map_neg, map_neg, actualFiniteAlgebraDualRingEquivPullback_trace]
  dsimp only [e₃]
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  change -e₄ ((1 : Γ(X, W)) ⊗ₜ[B₀ C] e₂.symm (Algebra.trace (T C) (B₀ C))) = _
  have htrace : e₂ ((1 : B₀ C) ⊗ₜ[B C] Algebra.trace (R C) (B C)) =
      Algebra.trace (T C) (B₀ C) :=
    actualFinitePrincipalOpenDualSectionsEquiv_trace f (U C)
      (isAffineOpen_opensRange (j C)) C.coefficient
  rw [← htrace, LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
