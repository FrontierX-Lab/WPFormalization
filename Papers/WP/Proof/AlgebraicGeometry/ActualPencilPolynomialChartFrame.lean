import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFreeReducedFibreDiscriminant

/-! A basis on either chart over the actual polynomial coordinate, with true tensor fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Polynomial Module TensorProduct

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    (f : A) (y : ι → A) (b : Basis (ι × ℕ) K A) (hb : ∀ i n, b (i, n) = y i * f ^ n)

include b hb in
theorem polynomial_frame [Finite ι] :
    letI := (aeval (R := K) f).toRingHom.toAlgebra
    ∃ a : Basis ι (Polynomial K) A, ∀ i, a i = y i := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := (aeval (R := K) f).toRingHom.toAlgebra
  let P := Submodule.span (Polynomial K) (Set.range y)
  have h : ⊤ ≤ P.restrictScalars K := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, n⟩, rfl⟩
    change b (i, n) ∈ P
    have he : b (i, n) = (X ^ n : Polynomial K) • y i := by
      rw [hb, Algebra.smul_def]
      change y i * f ^ n = aeval f (X ^ n : Polynomial K) * y i
      rw [map_pow, aeval_X, mul_comm]
    rw [he]
    exact P.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hli : LinearIndependent (Polynomial K) y := by
    rw [Fintype.linearIndependent_iff]
    intro z hz i
    let g : A →ₗ[K] Polynomial K :=
      b.constr K (fun p => if p.1 = i then X ^ p.2 else 0)
    have hg (j : ι) (t : Polynomial K) : g (t • y j) = if j = i then t else 0 := by
      induction t using Polynomial.induction_on' with
      | add t r ht hr =>
        rw [add_smul, map_add, ht, hr]
        split <;> simp
      | monomial n c =>
        have H : (monomial n c : Polynomial K) • y j = c • b (j,n) := by
          rw [hb, Algebra.smul_def, Algebra.smul_def]
          change aeval f (monomial n c : Polynomial K) * y j = _
          rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
          ac_rfl
        rw [H, map_smul, show g (b (j,n)) = if j = i then X ^ n else 0 from
          Basis.constr_basis _ _ _ _]
        split
        · rw [← C_mul_X_pow_eq_monomial]
          exact (Polynomial.C_mul' _ _).symm
        · exact smul_zero _
    have he := congrArg g hz
    rw [map_zero, map_sum] at he
    simpa only [hg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using he
  have ht : ⊤ ≤ P := fun z _ => h (Submodule.mem_top : z ∈ ⊤)
  exact ⟨Basis.mk hli ht, fun i => Basis.mk_apply _ _ _⟩

abbrev specialization (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (f : A) (x : K) :=
  letI := (aeval (R := K) f).toRingHom.toAlgebra
  letI := (evalRingHom x).toAlgebra
  K ⊗[Polynomial K] A

include b hb in
theorem reduced_general [Finite ι] [CharZero K] [Infinite K] [_root_.IsReduced A] :
    ∃ x : K, _root_.IsReduced (specialization K f x) := by
  let _ := (aeval (R := K) f).toRingHom.toAlgebra
  obtain ⟨a,_⟩ := polynomial_frame f y b hb
  let _ : Module.Finite (Polynomial K) A := Module.Finite.of_basis a
  let _ : Module.Free (Polynomial K) A := Module.Free.of_basis a
  obtain ⟨bad, hb', h⟩ := actualFiniteFreeReduced_polynomial_fibres K A
  obtain ⟨x,hx⟩ := hb'.exists_notMem
  exact ⟨x,h x hx⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
