import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Exact.Basic

/-! The coefficient short exact sequence associated with multiplication
on an original cyclic module. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (I : Ideal R) (a : R)

private abbrev q : R →ₗ[R] R ⧸ I := I.mkQ
private abbrev m : (R ⧸ I) →ₗ[R] (R ⧸ I) := a • LinearMap.id
private abbrev J : Ideal R := LinearMap.ker ((m I a).comp (q I))
private abbrev K : Ideal R := Submodule.comap (q I) (LinearMap.range (m I a))

private theorem le_J : I ≤ J I a := by
  intro x hx
  change m I a (q I x) = 0
  have hz : q I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hz, map_zero]

private theorem le_K : I ≤ K I a := by
  intro x hx
  change q I x ∈ LinearMap.range (m I a)
  have hz : q I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hz]
  exact (LinearMap.range (m I a)).zero_mem

private abbrev j : (R ⧸ J I a) →ₗ[R] (R ⧸ I) :=
  (J I a).liftQ ((m I a).comp (q I)) le_rfl

private abbrev p : (R ⧸ I) →ₗ[R] (R ⧸ K I a) :=
  I.mapQ (K I a) LinearMap.id (le_K I a)

private theorem exact_mul : Function.Exact (m I a) (p I a) := by
  intro z
  obtain ⟨x, rfl⟩ := I.mkQ_surjective z
  change Ideal.Quotient.mk (K I a) x = 0 ↔ x ∈ K I a
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Multiplication by an element on an original cyclic module factors into a
short exact sequence with cyclic submodule and quotient. -/
theorem actualQuotientCyclicCoefficientSequence :
    ∃ (J' K' : Ideal R) (i : (R ⧸ J') →ₗ[R] (R ⧸ I))
      (π : (R ⧸ I) →ₗ[R] (R ⧸ K')),
      I ≤ J' ∧ I ≤ K' ∧ (∀ b, a * b ∈ I → b ∈ J') ∧ a ∈ K' ∧
      Function.Injective i ∧ Function.Surjective π ∧ Function.Exact i π ∧
      Function.Exact (a • (LinearMap.id : (R ⧸ I) →ₗ[R] R ⧸ I)) π := by
  refine ⟨J I a, K I a, j I a, p I a, le_J I a, le_K I a, ?_, ?_, ?_, ?_, ?_, exact_mul I a⟩
  · intro b hb
    change a • (q I b) = 0
    change Ideal.Quotient.mk I (a * b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  · change q I a ∈ LinearMap.range (m I a)
    exact ⟨q I 1, congrArg (q I) (mul_one a)⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' _ _ rfl
  · intro z
    obtain ⟨x,rfl⟩ := (K I a).mkQ_surjective z
    exact ⟨q I x,rfl⟩
  · intro z
    rw [exact_mul I a z]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨b,rfl⟩ := I.mkQ_surjective w
      exact ⟨(J I a).mkQ b,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨b,rfl⟩ := (J I a).mkQ_surjective w
      exact ⟨q I b,rfl⟩

end WP.AlgebraicGeometry
