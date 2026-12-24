import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverResidue

/-! Reduced algebras over an algebraically closed field stay reduced after field extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open scoped TensorProduct

variable {k L B : Type} [Field k] [Field L] [Algebra k L] [CommRing B] [Algebra k B]

private theorem detected [IsAlgClosed k] [_root_.IsReduced B] [Algebra.FiniteType k B]
    (b : B) (h : ∀ φ : B →ₐ[k] k, φ b = 0) : b = 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  suffices b ∈ (⊥ : Ideal B).radical from
    IsNilpotent.eq_zero (show IsNilpotent b from this)
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨_, hm⟩
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let φ : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply φ.injective
  rw [map_zero]
  exact h (φ.comp (Ideal.Quotient.mkₐ k m))

private def coefficient (f : L →ₗ[k] k) : L ⊗[k] B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap.comp (f.rTensor B)

private theorem coefficient_nilpotent [IsAlgClosed k] [_root_.IsReduced B]
    [Algebra.FiniteType k B] {x : L ⊗[k] B} (hx : IsNilpotent x)
    (f : L →ₗ[k] k) : coefficient f x = 0 := by
  apply detected (k := k)
  intro φ
  let ev := Algebra.TensorProduct.lift (AlgHom.id k L) ((Algebra.ofId k L).comp φ)
    (fun _ _ => Commute.all _ _)
  have eq (z : L ⊗[k] B) : φ (coefficient f z) = f (ev z) := by
    induction z with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul l b =>
      simp [coefficient, ev, mul_comm l, ← Algebra.smul_def, mul_comm (f l)]
  rw [eq, (hx.map ev).eq_zero, map_zero]

theorem reduced_tensor [IsAlgClosed k] [_root_.IsReduced B] :
    _root_.IsReduced (L ⊗[k] B) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro A hA
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hA
  have : _root_.IsReduced A := isReduced_of_injective A.val Subtype.val_injective
  constructor
  intro x hx
  let u := Module.Free.chooseBasis k L
  let v := Module.Free.chooseBasis k A
  apply (u.tensorProduct v).repr.injective
  ext ⟨i, j⟩
  have eq (z : L ⊗[k] A) :
      (u.tensorProduct v).repr z (i, j) = v.repr (coefficient (u.coord i) z) j := by
    induction z with
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
    | tmul l b => simp [coefficient, Module.Basis.coord_apply, mul_comm]
  rw [eq, coefficient_nilpotent hx]
  simp


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
