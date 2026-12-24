import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceChartReduction
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalProperties.Basic

/-! Divisibility of trace functionals on a normal affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Free R B]

theorem eval_zero {K : Type} [Field K] [CharZero K] [Algebra R K] (u : B →ₐ[R] K)
    (x : B) (h : ∀ b, algebraMap R K (Algebra.trace R B (x * b)) = 0) :
    u x = 0 := by
  let w := Algebra.TensorProduct.lift (AlgHom.id K K) u (fun _ _ => Commute.all _ _)
  have hn : IsNilpotent ((1 : K) ⊗ₜ[R] x) := by
    apply nil_of_trace (K := K)
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [mul_add, map_add, ha, hb, zero_add]
    | tmul k b =>
      have he : k ⊗ₜ[R] b = k • ((1 : K) ⊗ₜ[R] b) := by
        rw [smul_tmul', smul_eq_mul,mul_one]
      rw [he, mul_smul_comm, map_smul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
        ← Algebra.baseChange_lmul, LinearMap.trace_baseChange, ← Algebra.trace_apply,
        h, smul_zero]
  have hz := (hn.map w).eq_zero
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at hz
  exact hz

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
