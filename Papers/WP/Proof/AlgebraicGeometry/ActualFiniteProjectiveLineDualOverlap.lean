import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePrincipalOpenDual
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowers
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The finite-dual lines on both original projective-line charts
restrict to the same actual Laurent overlap ring and preserve trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ProjectiveH1

section ActualPrincipalOpen

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (hU : IsAffineOpen U)
  (r : Γ(Y, U)) (Z : Y.Opens) (hZU : Z ≤ U) (hZ : Z = Y.basicOpen r)

private abbrev A := Γ(Y, U)
private abbrev B := Γ(X, f ⁻¹ᵁ U)
private abbrev C := Γ(Y, Z)
private abbrev D := Γ(X, f ⁻¹ᵁ Z)

local instance actualPrincipalOverlapOriginalAlgebra : Algebra (A U) (B f U) :=
  (f.app U).hom.toAlgebra

local instance actualPrincipalOverlapNewAlgebra : Algebra (C Z) (D f Z) :=
  (f.app Z).hom.toAlgebra

local instance actualPrincipalOverlapOriginalDual : Module (B f U) (Module.Dual (A U) (B f U)) :=
  actualFiniteAlgebraDualModule

local instance actualPrincipalOverlapNewDual : Module (D f Z) (Module.Dual (C Z) (D f Z)) :=
  actualFiniteAlgebraDualModule

private abbrev overlapSourceAction :=
  (X.presheaf.map (homOfLE (f.preimage_mono hZU)).op).hom.toAlgebra

variable [Module.Free (A U) (B f U)] [Module.Finite (A U) (B f U)]

/-- A genuine principal overlap can be supplied by its actual open
rather than by a choice of a basic-open expression. -/
def actualFinitePrincipalOverlapDualEquiv :
    letI := overlapSourceAction f U Z hZU
    D f Z ⊗[B f U] Module.Dual (A U) (B f U) ≃ₗ[D f Z] Module.Dual (C Z) (D f Z) := by
  subst Z
  exact actualFinitePrincipalOpenDualSectionsEquiv f U hU r

/-- The actual finite-dual comparison on the chosen original overlap
carries the genuine trace to the common actual trace. -/
theorem actualFinitePrincipalOverlapDualEquiv_trace :
    letI := overlapSourceAction f U Z hZU
    actualFinitePrincipalOverlapDualEquiv f U hU r Z hZU hZ
      ((1 : D f Z) ⊗ₜ[B f U] Algebra.trace (A U) (B f U)) =
      Algebra.trace (C Z) (D f Z) := by
  subst Z
  exact actualFinitePrincipalOpenDualSectionsEquiv_trace f U hU r

end ActualPrincipalOpen

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [IsFinite f] [Flat f]

private abbrev U (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private abbrev A₀ (i : Bool) := Γ(projectiveLine K, U K i)
private abbrev B₀ (i : Bool) := Γ(X, f ⁻¹ᵁ U K i)
private abbrev A₀₁ (K : Type) [Field K] := Γ(projectiveLine K, W K)
private abbrev B₀₁ := Γ(X, f ⁻¹ᵁ W K)

private theorem overlap_le_chart (i : Bool) : W K ≤ U K i := by
  change (lineOverlap K).opensRange ≤ U K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private theorem overlap_eq_basicOpen (i : Bool) :
    W K = (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) := by
  simpa only [pow_one] using (linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one).symm

local instance actualLineDualChartAlgebra (i : Bool) : Algebra (A₀ (K := K) i) (B₀ f i) :=
  (f.app (U K i)).hom.toAlgebra

local instance actualLineDualOverlapAlgebra : Algebra (A₀₁ K) (B₀₁ f) :=
  (f.app (W K)).hom.toAlgebra

local instance actualLineDualChartSource (i : Bool) :
    Module (B₀ f i) (Module.Dual (A₀ (K := K) i) (B₀ f i)) :=
  actualFiniteAlgebraDualModule

local instance actualLineDualOverlapSource : Module (B₀₁ f) (Module.Dual (A₀₁ K) (B₀₁ f)) :=
  actualFiniteAlgebraDualModule

/-- The Laurent overlap has its literal source chart restriction action. -/
@[instance_reducible]
def actualFiniteProjectiveLineDualOverlapAlgebra (i : Bool) : Algebra (B₀ f i) (B₀₁ f) :=
  overlapSourceAction f (U K i) (W K) (overlap_le_chart i)

/-- The actual finite flat section algebra is finite free on each
original line chart over the actual polynomial coefficient ring. -/
theorem actualFiniteFlatProjectiveLineChartSections_finite_free (i : Bool) :
    Module.Finite (A₀ (K := K) i) (B₀ f i) ∧ Module.Free (A₀ (K := K) i) (B₀ f i) := by
  let e := (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv
  let : IsDomain (A₀ (K := K) i) := MulEquiv.isDomain (Polynomial K) e.toMulEquiv
  let : IsPrincipalIdealRing (A₀ (K := K) i) :=
    IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have hU := isAffineOpen_opensRange (linePolynomialChart K i)
  let : Module.Finite (A₀ (K := K) i) (B₀ f i) := f.finite_app (U K i) hU
  let : Module.Flat (A₀ (K := K) i) (B₀ f i) := by
    change (f.app (U K i)).hom.Flat
    rw [f.app_eq_appLE]
    exact HasRingHomProperty.appLE @Flat f inferInstance ⟨U K i, hU⟩
      ⟨f ⁻¹ᵁ U K i, hU.preimage f⟩ le_rfl
  exact ⟨inferInstance, inferInstance⟩

/-- The finite dual on either actual line chart has one and the same
literal finite dual on their genuine Laurent overlap. -/
def actualFiniteProjectiveLineDualOverlapEquiv (i : Bool) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    B₀₁ f ⊗[B₀ f i] Module.Dual (A₀ (K := K) i) (B₀ f i) ≃ₗ[B₀₁ f]
      Module.Dual (A₀₁ K) (B₀₁ f) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).1
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).2
  exact actualFinitePrincipalOverlapDualEquiv f (U K i)
    (isAffineOpen_opensRange (linePolynomialChart K i)) (linePositivePowerChartCoordinate K i)
    (W K) (overlap_le_chart i) (overlap_eq_basicOpen i)

/-- Both genuine actual coefficient-change maps preserve the trace on
the same literal Laurent overlap. -/
theorem actualFiniteProjectiveLineDualOverlapEquiv_trace (i : Bool) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    actualFiniteProjectiveLineDualOverlapEquiv f i
      ((1 : B₀₁ f) ⊗ₜ[B₀ f i] Algebra.trace (A₀ (K := K) i) (B₀ f i)) =
      Algebra.trace (A₀₁ K) (B₀₁ f) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).1
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).2
  exact actualFinitePrincipalOverlapDualEquiv_trace f (U K i)
    (isAffineOpen_opensRange (linePolynomialChart K i)) (linePositivePowerChartCoordinate K i)
    (W K) (overlap_le_chart i) (overlap_eq_basicOpen i)

end WP.AlgebraicGeometry.ProjectiveH1
