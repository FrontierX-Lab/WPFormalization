import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceParameter

/-! Dimensions of cokernels of the two local parameters of a split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

open PencilTangent

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
    [IsDomain R] [Module.Finite R B] [Free R B]
    (ρ : R →ₐ[K] K) {t : R} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)

/- The two coordinate functions give different parameters on the closed nodal fibre. -/
include hk ht in
theorem node_bound {q : B} (hq : q ^ 2 = (algebraMap R B t) ^ 2)
    (h : ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = f (q * y)) :
    Module.Finite K (TraceDefect R B) ∧ finrank K (TraceDefect R B) ≤ finrank R B := by
  let T := parameter K (Dual R B) t
  let U := (LinearMap.mulLeft R q).dualMap.restrictScalars K
  have he : U.comp U = T.comp T := by
    ext f x
    change f (q * (q * x)) = t * (t * f x)
    rw [← mul_assoc, ← sq, hq, sq, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hi : Injective T := smul_right_injective _ ht
  obtain ⟨_,he'⟩ := parameter_dimension (B := Dual R B) ρ hk
  obtain ⟨_,hd⟩ := equal_squares U T he hi
  let P := (Algebra.traceForm R B).range.restrictScalars K
  have hP : U.range ≤ P := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨x,hx⟩ := h f
    exact ⟨x,LinearMap.ext hx⟩
  have hs := Submodule.factor_surjective hP
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  change finrank K (Dual R B ⧸ T.range) = _ at he'
  rw [hd, he', ← (Module.Free.chooseBasis R B).toDualEquiv.finrank_eq] at hle
  exact ⟨Module.Finite.of_surjective _ hs, hle⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
