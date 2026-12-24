import Papers.WP.Proof.AlgebraicGeometry.ActualReducedFiniteAlgebraTraceFrame
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual trace of a finite free reduced algebra over a domain
detects maps from its genuine finite dual to torsion-free modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R B : Type) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
  [Module.Finite R B] [Module.Free R B]

private abbrev K := FractionRing R
private abbrev G := K R ⊗[R] B
private abbrev D := Module.Dual R B
private abbrev DG := Module.Dual (K R) (G R B)

local instance traceExtSourceAction : Module B (D R B) := actualFiniteAlgebraDualModule
local instance traceExtFractionSourceAction : Module (G R B) (DG R B) :=
  actualFiniteAlgebraDualModule
local instance traceExtFractionSourceAlgebra : Algebra B (G R B) :=
  Algebra.TensorProduct.rightAlgebra

private def incline (v : D R B) : DG R B :=
  actualFiniteAlgebraDualSourceBaseChange R B (K R) ((1 : G R B) ⊗ₜ[B] v)

omit [IsDomain R] in
private theorem incline_apply (v : D R B) (b : B) :
    incline R B v ((1 : K R) ⊗ₜ[R] b) = algebraMap R (K R) (v b) := by
  rw [incline, Algebra.TensorProduct.one_def, actualFiniteAlgebraDualSourceBaseChange_tmul,
    one_smul, actualFiniteAlgebraDualBaseChange_tmul, mul_one, one_mul]

omit [IsDomain R] in
private theorem incline_injective : Function.Injective (incline R B) := by
  intro v w h
  apply LinearMap.ext
  intro b
  apply IsFractionRing.injective R (K R)
  have hb := DFunLike.congr_fun h ((1 : K R) ⊗ₜ[R] b)
  rwa [incline_apply, incline_apply] at hb

omit [IsDomain R] in
private theorem incline_smul_source (b : B) (v : D R B) :
    incline R B (b • v) = algebraMap B (G R B) b • incline R B v := by
  rw [incline, incline, ← map_smul]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  congr 1
  change (1 : G R B) ⊗ₜ[B] (b • v) = (algebraMap B (G R B) b) ⊗ₜ[B] v
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private instance traceExtTower : IsScalarTower R B (D R B) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r v
  apply LinearMap.ext
  intro b
  rw [actualFiniteAlgebraDualModule_smul_apply]
  change v (algebraMap R B r * b) = r • v b
  rw [← Algebra.smul_def, map_smul]

variable [CharZero R] [IsReduced B]

set_option maxHeartbeats 1700000 in
-- Descend the true trace generator of the fraction algebra through the actual localization.
/-- Each finite dual vector has a nonzero original scalar multiple
in the original source span of the genuine trace. -/
theorem actualReducedFiniteFreeAlgebra_trace_clearsDenominator (v : D R B) :
    ∃ (r : R) (b : B), r ≠ 0 ∧ r • v = b • Algebra.trace R B := by
  let S := Algebra.algebraMapSubmonoid B (nonZeroDivisors R)
  let : IsLocalization S (G R B) := inferInstance
  let : IsReduced (G R B) := isReduced_localizationPreserves S _ inferInstance
  let : CharZero (K R) := ⟨fun m n h => by
    apply Nat.cast_injective (R := R)
    apply IsFractionRing.injective R (K R)
    simpa only [map_natCast] using h⟩
  let e := actualReducedFiniteAlgebra_traceFrame (K R) (G R B)
  obtain ⟨x, hx⟩ := e.surjective (incline R B v)
  rw [actualReducedFiniteAlgebra_traceFrame_apply] at hx
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj S x
  obtain ⟨r, hr, hr'⟩ := s.property
  have hn : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have hc : algebraMap B (G R B) (algebraMap R B r) * x = algebraMap B (G R B) b := by
    rw [mul_comm, show algebraMap R B r = (s : B) from hr']
    exact hs
  refine ⟨r, b, hn, (incline_injective R B) ?_⟩
  rw [← IsScalarTower.algebraMap_smul B, incline_smul_source, incline_smul_source, ← hx,
    smul_smul, hc]
  rw [incline, actualFiniteAlgebraDualSourceBaseChange_trace]

/-- Over the actual reduced finite free algebra the genuine trace
uniquely determines maps from the finite dual to any ground-torsion-free module. -/
theorem actualReducedFiniteFreeAlgebra_trace_ext (N : Type) [AddCommGroup N]
    [Module R N] [Module B N] [IsScalarTower R B N] [Module.IsTorsionFree R N]
    (a b : D R B →ₗ[B] N) (h : a (Algebra.trace R B) = b (Algebra.trace R B)) :
    a = b := by
  apply LinearMap.ext
  intro v
  obtain ⟨r, z, hr, hv⟩ := actualReducedFiniteFreeAlgebra_trace_clearsDenominator R B v
  apply smul_right_injective N hr
  change r • a v = r • b v
  have ha := (a.restrictScalars R).map_smul r v
  have hb := (b.restrictScalars R).map_smul r v
  change a (r • v) = r • a v at ha
  change b (r • v) = r • b v at hb
  rw [← ha, ← hb, hv, map_smul, map_smul, h]

end WP.AlgebraicGeometry
