import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSaturated

/-! Clearing the relative trace denominator and specializing it on an entire fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B S : Type} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    [Module.Finite R B] [Free R B]

def Clears (R : Type) [CommRing R] [Algebra R B] (q : B) : Prop :=
  ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = f (q * y)

theorem reduced_injective (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [CharZero R] [IsReduced B] [Module.Finite R B] [Free R B] :
    Injective (Algebra.traceForm R B) := by
  classical
  have h := actualFiniteFreeReduced_discr_ne_zero (Free.chooseBasis R B)
  rw [Algebra.discr_def, Algebra.traceMatrix_of_basis,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero] at h
  exact (injective_iff_map_eq_zero _).mpr fun x hx => h.1 x (fun y => DFunLike.congr_fun hx y)

theorem specialize (hs : Surjective (algebraMap R S)) {q : B} (h : Clears R q) :
    Clears S ((1 : S) ⊗ₜ[R] q) := by
  intro f
  classical
  let b := Free.chooseBasis R B
  let l := (f.restrictScalars R).comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B)).toLinearMap
  choose y hy using fun i => hs (l (b i))
  let g := b.constr R y
  have he : (Algebra.linearMap R S).comp g = l := by
    apply b.ext
    intro i
    change algebraMap R S ((b.constr R y) (b i)) = _
    rw [Basis.constr_basis, hy]
  obtain ⟨x,hx⟩ := h g
  refine ⟨1 ⊗ₜ[R] x,?_⟩
  intro z
  obtain ⟨c,rfl⟩ := Algebra.TensorProduct.includeRight_surjective B hs z
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
    ← Algebra.baseChange_lmul, LinearMap.trace_baseChange, ← Algebra.trace_apply, hx]
  exact DFunLike.congr_fun he (q * c)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
