import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSpecialization

/-! Radical of the trace form on a finite algebra in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K] [CharZero K]

theorem nil_of_trace {A : Type} [CommRing A] [Algebra K A] [Module.Finite K A]
    (x : A) (h : ∀ y, Algebra.trace K A (x * y) = 0) : IsNilpotent x := by
  let : IsArtinianRing A := isArtinian_of_tower K inferInstance
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : A)
  change x ^ (n + 1) * y = x ^ n * 1 at hy
  rw [mul_one] at hy
  let u := x * y
  have hs (j : ℕ) : x ^ n * u ^ j = x ^ n := by
    induction j with
    | zero => rw [pow_zero, mul_one]
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih]
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * y) (pow_succ x n).symm).trans hy)
  have he : IsIdempotentElem (u ^ (n + 1)) := by
    change u ^ (n + 1) * u ^ (n + 1) = _
    have hu : u ^ (n + 1) = x ^ n * (y ^ n * u) := by
      rw [pow_succ, ← mul_assoc (x ^ n), ← mul_pow]
    conv_lhs => lhs; rw [hu]
    rw [mul_right_comm, hs, ← hu]
  have hh : Algebra.trace K A (u ^ (n + 1)) = 0 := by
    rw [pow_succ']
    change Algebra.trace K A (x * y * _) = 0
    rw [mul_assoc]
    exact h _
  have hz : Algebra.lmul K A (u ^ (n + 1)) = 0 :=
    (LinearMap.IsIdempotentElem.trace_eq_zero_iff (he.map (Algebra.lmul K A))).mp hh
  have h0 := (Algebra.lmul_injective (R := K)) (hz.trans (map_zero _).symm)
  exact ⟨n, by rw [← hs (n+1), h0, mul_zero]⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
