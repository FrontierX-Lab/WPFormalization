import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineDualOverlap

/-! The finite-dual comparison evaluates on the actual restricted source
sections by the literal restriction of the original value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry

section Affine

variable {R B S T : Type} [CommRing R] [CommRing B] [CommRing S] [CommRing T]
  [Algebra R B] [Algebra R S] [Algebra S T] [Algebra B T]
  [Module.Free R B] [Module.Finite R B]

local instance evaluationOriginalDual : Module B (Module.Dual R B) := actualFiniteAlgebraDualModule
local instance evaluationTargetDual : Module T (Module.Dual S T) := actualFiniteAlgebraDualModule
local instance evaluationTensorDual : Module (S ⊗[R] B) (Module.Dual S (S ⊗[R] B)) :=
  actualFiniteAlgebraDualModule
local instance evaluationTensorAlgebra : Algebra B (S ⊗[R] B) :=
  Algebra.TensorProduct.rightAlgebra

/-- Literal finite-dual extension on a genuine affine tensor compares
the original evaluation by the original base coefficient map. -/
theorem actualFiniteAlgebraDualAffineTransport_evaluate_original
    (e : S ⊗[R] B ≃ₐ[S] T) (he : ∀ b : B, e ((1 : S) ⊗ₜ[R] b) = algebraMap B T b)
    (l : Module.Dual R B) (b : B) :
    actualFiniteAlgebraDualAffineTransport e he ((1 : T) ⊗ₜ[B] l) (algebraMap B T b) =
      algebraMap R S (l b) := by
  change actualFiniteAlgebraDualSourceBaseChange R B S
    (e.symm 1 ⊗ₜ[B] l) (e.symm (algebraMap B T b)) = _
  rw [map_one, Algebra.TensorProduct.one_def, ← he, AlgEquiv.symm_apply_apply,
    actualFiniteAlgebraDualSourceBaseChange_tmul, one_smul, actualFiniteAlgebraDualBaseChange_tmul,
    mul_one, one_mul]

end Affine

namespace MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (hU : IsAffineOpen U)
  (r : Γ(Y, U))

private abbrev evalOriginalCoeff := Γ(Y, U)
private abbrev evalOriginalSource := Γ(X, f ⁻¹ᵁ U)
private abbrev evalLocalization := Localization.Away r
private abbrev evalTargetOpen := Y.basicOpen r
private abbrev evalSourceOpen := f ⁻¹ᵁ evalTargetOpen U r
private abbrev evalTargetRing := Γ(Y, evalTargetOpen U r)
private abbrev evalSourceRing := Γ(X, evalSourceOpen f U r)
private abbrev targetRestrict := Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op
private abbrev sourceRestrict := X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op

local instance principalEvaluationGround : Algebra (evalOriginalCoeff U) (evalOriginalSource f U) :=
  (f.app U).hom.toAlgebra
local instance principalEvaluationTarget : Algebra (evalTargetRing U r) (evalSourceRing f U r) :=
  (f.app (evalTargetOpen U r)).hom.toAlgebra
local instance principalEvaluationOriginalDual :
    Module (evalOriginalSource f U) (Module.Dual (evalOriginalCoeff U) (evalOriginalSource f U)) :=
  actualFiniteAlgebraDualModule
local instance principalEvaluationTargetDual :
    Module (evalSourceRing f U r) (Module.Dual (evalTargetRing U r) (evalSourceRing f U r)) :=
  actualFiniteAlgebraDualModule

variable [Module.Free (evalOriginalCoeff U) (evalOriginalSource f U)]
  [Module.Finite (evalOriginalCoeff U) (evalOriginalSource f U)]

set_option maxHeartbeats 1050000 in
-- Use the literal source and coefficient isomorphisms on this original affine principal open.
/-- The finite-dual comparison on a principal open evaluates the
restricted dual on the restricted source function by literal restriction. -/
theorem actualFinitePrincipalOpenDualSectionsEquiv_evaluate_original
    (l : Module.Dual (evalOriginalCoeff U) (evalOriginalSource f U)) (b : evalOriginalSource f U) :
    letI := (sourceRestrict f U r).hom.toAlgebra
    actualFinitePrincipalOpenDualSectionsEquiv f U hU r
      ((1 : evalSourceRing f U r) ⊗ₜ[evalOriginalSource f U] l) (sourceRestrict f U r b) =
        targetRestrict U r (l b) := by
  let := (sourceRestrict f U r).hom.toAlgebra
  let := actualFinitePrincipalOpenAlgebra f U hU r
  let := actualFiniteAlgebraDualModule (R := evalLocalization U r) (B := evalSourceRing f U r)
  let e := actualAffineBasicOpenCoefficientEquiv U hU r
  let q := actualFinitePrincipalOpenTensorEquiv f U hU r
  let hq := actualFinitePrincipalOpenTensorEquiv_source f U hU r
  change e (actualFiniteAlgebraDualAffineTransport q hq
    ((1 : evalSourceRing f U r) ⊗ₜ[evalOriginalSource f U] l)
      (algebraMap (evalOriginalSource f U) (evalSourceRing f U r) b)) = _
  rw [actualFiniteAlgebraDualAffineTransport_evaluate_original]
  exact e.commutes (l b)

end MarkedCurves

namespace ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]

private abbrev U (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev V := (lineOverlap K).opensRange
private abbrev A (i : Bool) := Γ(projectiveLine K, U (K := K) i)
private abbrev B (i : Bool) := Γ(X, f ⁻¹ᵁ U (K := K) i)
private abbrev C := Γ(projectiveLine K, V (K := K))
private abbrev T := Γ(X, f ⁻¹ᵁ V (K := K))
private theorem hV (i : Bool) : V (K := K) ≤ U (K := K) i := by
  change (lineOverlap K).opensRange ≤ _
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

local instance overlapEvaluationGround (i : Bool) : Algebra (A (K := K) i) (B f i) :=
  (f.app (U (K := K) i)).hom.toAlgebra
local instance overlapEvaluationTarget : Algebra (C (K := K)) (T f) :=
  (f.app (V (K := K))).hom.toAlgebra
local instance overlapEvaluationOriginalDual (i : Bool) : Module (B f i)
    (Module.Dual (A (K := K) i) (B f i)) :=
  actualFiniteAlgebraDualModule
local instance overlapEvaluationTargetDual : Module (T f) (Module.Dual (C (K := K)) (T f)) :=
  actualFiniteAlgebraDualModule

set_option maxHeartbeats 1300000 in
-- Transport the principal-open evaluation solely through the equality of genuine original opens.
/-- On the actual common Laurent overlap, the original finite-dual
extension of either chart reads precisely the original evaluation. -/
theorem actualFiniteProjectiveLineDualOverlapEquiv_evaluate_original (i : Bool)
    (l : Module.Dual (A (K := K) i) (B f i)) (b : B f i) :
    letI := actualFiniteProjectiveLineDualOverlapAlgebra f i
    actualFiniteProjectiveLineDualOverlapEquiv f i ((1 : T f) ⊗ₜ[B f i] l)
      ((X.presheaf.map (homOfLE (f.preimage_mono (hV i))).op) b) =
      ((projectiveLine K).presheaf.map (homOfLE (hV i)).op) (l b) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).1
  let := (actualFiniteFlatProjectiveLineChartSections_finite_free f i).2
  let r := linePositivePowerChartCoordinate K i
  have hr : V (K := K) = (projectiveLine K).basicOpen r := by
    simpa [r] using (linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one).symm
  have H (Z : (projectiveLine K).Opens) (hZ : Z ≤ U (K := K) i)
      (eZ : Z = (projectiveLine K).basicOpen r) :
      letI := (f.app Z).hom.toAlgebra
      letI := (X.presheaf.map (homOfLE (f.preimage_mono hZ)).op).hom.toAlgebra
      letI := actualFiniteAlgebraDualModule (R := Γ(projectiveLine K, Z)) (B := Γ(X, f ⁻¹ᵁ Z))
      actualFinitePrincipalOverlapDualEquiv f _ (isAffineOpen_opensRange (linePolynomialChart K i))
        r Z hZ eZ ((1 : Γ(X, f ⁻¹ᵁ Z)) ⊗ₜ[B f i] l)
          ((X.presheaf.map (homOfLE (f.preimage_mono hZ)).op) b) =
        ((projectiveLine K).presheaf.map (homOfLE hZ).op) (l b) := by
    subst Z
    exact MarkedCurves.actualFinitePrincipalOpenDualSectionsEquiv_evaluate_original
      f _ (isAffineOpen_opensRange (linePolynomialChart K i)) r l b
  exact H (V (K := K)) (hV i) hr

end ProjectiveH1

end WP.AlgebraicGeometry
