import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceRadical

/-! Radical of the trace form on a finite algebra in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K] [CharZero K]

variable {R B : Type} [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
    [Algebra K B] [Free R B] [Module.Finite R B]
    (ρ : R →ₐ[K] K)

theorem eval_zero_of_trace (b : B) (h : ∀ c, ρ (Algebra.trace R B (b * c)) = 0)
    (u : B →ₐ[K] K) (hu : ∀ r, u (algebraMap R B r) = ρ r) : u b = 0 := by
  let : Algebra R K := ρ.toRingHom.toAlgebra
  let v : B →ₐ[R] K := {toRingHom := u.toRingHom, commutes' := hu}
  let w := Algebra.TensorProduct.lift (AlgHom.id K K) v (fun _ _ => Commute.all _ _)
  have hs : Surjective (algebraMap R K) := by
    intro k
    exact ⟨algebraMap K R k,ρ.commutes k⟩
  have hn : IsNilpotent ((1 : K) ⊗ₜ[R] b) := by
    apply nil_of_trace (K := K)
    intro z
    obtain ⟨c,rfl⟩ := Algebra.TensorProduct.includeRight_surjective B hs z
    rw [Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
      ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]
    exact h c
  have hz := (hn.map w).eq_zero
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at hz
  exact hz

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
