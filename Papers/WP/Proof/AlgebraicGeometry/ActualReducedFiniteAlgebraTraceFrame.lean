import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualSourceBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module

/-! A finite reduced commutative algebra over a characteristic-zero
field has its genuine finite dual framed by the actual algebra trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

variable (K E : Type) [Field K] [CharZero K] [CommRing E] [Algebra K E]
  [Module.Finite K E] [IsReduced E]

include K in
omit [CharZero K] in
private theorem exists_nonzero_idempotent_mul {x : E} (hx : x ≠ 0) :
    ∃ y : E, x * y ≠ 0 ∧ IsIdempotentElem (x * y) := by
  classical
  let : IsArtinianRing E := IsArtinianRing.of_finite K E
  let e := IsArtinianRing.equivPi E
  let (i : MaximalSpectrum E) : Field (E ⧸ i.asIdeal) :=
    IsArtinianRing.fieldOfSubtypeIsMaximal E i
  have h : ∃ i, e x i ≠ 0 := by
    by_contra! h
    apply hx
    apply e.injective
    ext i
    rw [map_zero]
    exact h i
  obtain ⟨i, hi⟩ := h
  let y := e.symm (Pi.single i (e x i)⁻¹)
  have hxy : e (x * y) = Pi.single i (1 : E ⧸ i.asIdeal) := by
    rw [map_mul, AlgEquiv.apply_symm_apply]
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [Pi.single_eq_of_ne hj]
  refine ⟨y, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hxy
    have h0 := congrFun hxy i
    simp at h0
  · change (x * y) * (x * y) = x * y
    apply e.injective
    rw [map_mul, hxy]
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]

/-- The true finite trace pairing is nondegenerate on any reduced
finite algebra in characteristic zero, including products of fields. -/
theorem actualReducedFiniteAlgebra_traceForm_injective :
    Function.Injective (Algebra.traceForm K E) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change (Algebra.traceForm K E) x = 0 at hx
  by_contra hn
  obtain ⟨y, hy, he⟩ := exists_nonzero_idempotent_mul K E hn
  let p := (Algebra.lmul K E) (x * y)
  have hp : IsIdempotentElem p := by
    change p * p = p
    dsimp only [p]
    rw [← map_mul]
    exact congrArg (Algebra.lmul K E) he
  have ht := DFunLike.congr_fun hx y
  rw [Algebra.traceForm_apply, LinearMap.zero_apply, Algebra.trace_apply] at ht
  have hp0 : p = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hp).mp ht
  have hy0 := DFunLike.congr_fun hp0 (1 : E)
  change (x * y) * 1 = 0 at hy0
  exact hy (by simpa only [mul_one] using hy0)

local instance reducedFiniteAlgebraDualModule : Module E (Module.Dual K E) :=
  actualFiniteAlgebraDualModule

/-- The actual trace is a frame for the finite dual over the genuine
reduced finite source algebra. -/
def actualReducedFiniteAlgebra_traceFrame : E ≃ₗ[E] Module.Dual K E := by
  let q := LinearMap.toSpanSingleton E (Module.Dual K E) (Algebra.trace K E)
  have h : (q : E → Module.Dual K E) = Algebra.traceForm K E := by
    funext x
    apply LinearMap.ext
    intro y
    exact actualFiniteAlgebraDualModule_smul_apply x y (Algebra.trace K E)
  refine LinearEquiv.ofBijective q ?_
  rw [h]
  have hI := actualReducedFiniteAlgebra_traceForm_injective K E
  exact ⟨hI, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Algebra.traceForm K E) (Subspace.dual_finrank_eq (K := K) (V := E)).symm).mp hI⟩

/-- The unit in the original reduced source frame is the literal trace. -/
theorem actualReducedFiniteAlgebra_traceFrame_apply (x : E) :
    actualReducedFiniteAlgebra_traceFrame K E x = x • Algebra.trace K E :=
  rfl

end WP.AlgebraicGeometry
