import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPolynomialChartFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFreeAlgebra

/-! Recognizing an algebra on a given basis as a fibre of the table. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Module TensorProduct Table

variable {K T ι : Type} [Field K] [CommRing T] [Algebra K T]

theorem carrier_of_mult [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {o : ι}
    {t : Table d K} (h : Good o t) (w : Bool → K) (a : Basis ι K T)
    (hu : a o = 1)
    (ha : ∀ i j, ∑ k, MvPolynomial.eval w (entry t i j k) • a k = a i * a j) :
    Nonempty (Carrier h (MvPolynomial.eval w) ≃ₐ[K] T) := by
  let π := Carrier.coordinates h (MvPolynomial.eval w)
  let E := π.trans a.equivFun.symm
  have he (x) : E x = ∑ k, π x k • a k := a.equivFun_symm_apply _
  refine ⟨AlgEquiv.ofLinearEquiv E ?_ ?_⟩
  · rw [he]
    change ∑ k, (if k = o then (1 : K) else 0) • a k = 1
    simp [ite_smul,hu]
  · intro x y
    rw [he,he,he]
    change ∑ k, mult (MvPolynomial.eval w) t (π x) (π y) k • a k = _
    rw [Finset.sum_mul]
    simp only [mult, Finset.sum_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← ha, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul, mul_smul]

variable (f : T) (x : K)

theorem specialization_surjective :
    letI := (Polynomial.aeval (R := K) f).toRingHom.toAlgebra
    letI := (Polynomial.evalRingHom x).toAlgebra
    ∃ φ : T →+* specialization K f x, Function.Surjective φ ∧
      φ f = algebraMap K (specialization K f x) x ∧
      (∀ k : K, φ (algebraMap K T k) = algebraMap K (specialization K f x) k) ∧
      ∀ a, φ a = 1 ⊗ₜ[Polynomial K] a := by
  let _ := (Polynomial.aeval (R := K) f).toRingHom.toAlgebra
  let _ := (Polynomial.evalRingHom x).toAlgebra
  let φ : T →ₐ[Polynomial K] K ⊗[Polynomial K] T := Algebra.TensorProduct.includeRight
  have hr (p : Polynomial K) : φ (Polynomial.aeval f p) =
      algebraMap K (specialization K f x) (p.eval x) := by
    change φ (algebraMap (Polynomial K) T p) = _
    rw [φ.commutes]
    exact IsScalarTower.algebraMap_apply (Polynomial K) K _ p
  have hs : Function.Surjective (algebraMap (Polynomial K) K) := fun k =>
    ⟨Polynomial.C k, Polynomial.eval_C⟩
  refine ⟨φ.toRingHom, Algebra.TensorProduct.includeRight_surjective T hs,
    ?_, fun k => ?_, fun _ => rfl⟩
  · simpa only [Polynomial.aeval_X, Polynomial.eval_X] using! hr Polynomial.X
  · simpa only [Polynomial.aeval_C, Polynomial.eval_C] using! hr (Polynomial.C k)

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
