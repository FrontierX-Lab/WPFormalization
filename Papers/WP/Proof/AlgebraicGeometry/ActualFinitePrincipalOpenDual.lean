import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePrincipalOpenSourceCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualAffineTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualCoefficientEquiv

/-! The finite dual on a genuine original principal open is the
literal affine restriction of the original source module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (hU : IsAffineOpen U)
  (r : Γ(Y, U))

private abbrev A := Γ(Y, U)
private abbrev B := Γ(X, f ⁻¹ᵁ U)
private abbrev S := Localization.Away r
private abbrev T := Γ(X, f ⁻¹ᵁ Y.basicOpen r)
private abbrev V := Γ(Y, Y.basicOpen r)
private abbrev hWV := f.preimage_mono (Y.basicOpen_le r)

local instance principalDualOriginalScalarAlgebra : Algebra (A U) (B f U) :=
  (f.app U).hom.toAlgebra

local instance principalDualOriginalSourceAlgebra : Algebra (B f U) (T f U r) :=
  (X.presheaf.map (homOfLE (hWV f U r)).op).hom.toAlgebra

local instance principalDualOriginalSourceModule : Module (B f U) (Module.Dual (A U) (B f U)) :=
  actualFiniteAlgebraDualModule

local instance principalDualActualTargetAlgebra : Algebra (V U r) (T f U r) :=
  (f.app (Y.basicOpen r)).hom.toAlgebra

local instance principalDualActualTargetModule : Module (T f U r) (Module.Dual (V U r) (T f U r)) :=
  actualFiniteAlgebraDualModule

variable [Module.Free (A U) (B f U)] [Module.Finite (A U) (B f U)]

/-- The finite dual restricts to the actual principal-open source
linearly over its literal original source ring. -/
def actualFinitePrincipalOpenDualEquiv :
    letI := actualFinitePrincipalOpenAlgebra f U hU r
    letI := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
    T f U r ⊗[B f U] Module.Dual (A U) (B f U) ≃ₗ[T f U r]
      Module.Dual (S U r) (T f U r) := by
  let := actualFinitePrincipalOpenAlgebra f U hU r
  let := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
  exact actualFiniteAlgebraDualAffineTransport (actualFinitePrincipalOpenTensorEquiv f U hU r)
    (actualFinitePrincipalOpenTensorEquiv_source f U hU r)

/-- The actual affine restriction of the finite dual carries the
original trace to the trace over the original principal-open coefficient ring. -/
theorem actualFinitePrincipalOpenDualEquiv_trace :
    letI := actualFinitePrincipalOpenAlgebra f U hU r
    letI := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
    actualFinitePrincipalOpenDualEquiv f U hU r
      ((1 : T f U r) ⊗ₜ[B f U] Algebra.trace (A U) (B f U)) =
      Algebra.trace (S U r) (T f U r) := by
  let := actualFinitePrincipalOpenAlgebra f U hU r
  let := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
  exact actualFiniteAlgebraDualAffineTransport_trace (actualFinitePrincipalOpenTensorEquiv f U hU r)
    (actualFinitePrincipalOpenTensorEquiv_source f U hU r)

/-- The actual finite-dual restriction reaches the literal structure
sheaf sections of the target principal open. -/
def actualFinitePrincipalOpenDualSectionsEquiv :
    T f U r ⊗[B f U] Module.Dual (A U) (B f U) ≃ₗ[T f U r]
      Module.Dual (V U r) (T f U r) := by
  let := actualFinitePrincipalOpenAlgebra f U hU r
  let := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
  let e := (actualAffineBasicOpenCoefficientEquiv U hU r).toRingEquiv
  exact (actualFinitePrincipalOpenDualEquiv f U hU r).trans
    (actualFiniteAlgebraDualCoefficientEquiv (B := T f U r) e fun _ => rfl)

/-- The actual source comparison preserves the trace when it is read
in the literal target principal-open sections. -/
theorem actualFinitePrincipalOpenDualSectionsEquiv_trace :
    actualFinitePrincipalOpenDualSectionsEquiv f U hU r
      ((1 : T f U r) ⊗ₜ[B f U] Algebra.trace (A U) (B f U)) =
      Algebra.trace (V U r) (T f U r) := by
  let := actualFinitePrincipalOpenAlgebra f U hU r
  let := actualFiniteAlgebraDualModule (R := S U r) (B := T f U r)
  let e := (actualAffineBasicOpenCoefficientEquiv U hU r).toRingEquiv
  change actualFiniteAlgebraDualCoefficientEquiv (B := T f U r) e (fun _ => rfl)
    (actualFinitePrincipalOpenDualEquiv f U hU r _) = _
  rw [actualFinitePrincipalOpenDualEquiv_trace, actualFiniteAlgebraDualCoefficientEquiv_trace]

end WP.AlgebraicGeometry.MarkedCurves
