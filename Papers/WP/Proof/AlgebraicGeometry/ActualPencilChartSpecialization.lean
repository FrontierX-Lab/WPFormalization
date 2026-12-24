import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTranslatedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffinePoint

/-! The literal table at an affine-line point is the coordinate fibre of the chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Module Table TensorProduct PencilLift

variable {K T ι : Type} [Field K] [CommRing T] [Algebra K T] [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {o : ι} {t : Table d K}

theorem chart_equiv (h : Good o t) (f : T) (y : ι → T) (hy : y o = 1)
    (b : Basis (ι × ℕ) K T) (hb : ∀ i n, b (i, n) = y i * f ^ n)
    (x : K) (w : Bool → K) (r : ∀ n, Monomial d n → ℕ)
    (hw : ∀ n (z : Monomial d n),
      w false ^ z.val.2 * w true ^ (n - (d z.val.1 + z.val.2)) = x ^ r n z)
    (he : ∀ i j, ∑ z : Monomial d (d i + d j), algebraMap K T (t ⟨(i, j), z⟩) *
        (y z.val.1 * f ^ r _ z) = y i * y j) :
    Nonempty (Carrier h (MvPolynomial.eval w) ≃ₐ[K] specialization K f x) := by
  let _ := (Polynomial.aeval (R := K) f).toRingHom.toAlgebra
  let _ := (Polynomial.evalRingHom x).toAlgebra
  obtain ⟨φ,_,hf,hk,hφ⟩ := specialization_surjective f x
  obtain ⟨a, ha⟩ := polynomial_frame f y b hb
  have hv (i) : (a.baseChange K) i = φ (y i) := by
    rw [Basis.baseChange_apply, ha, hφ]
  apply carrier_of_mult h w (a.baseChange K) (by rw [hv,hy,map_one])
  intro i j
  rw [hv,hv,← map_mul, ← he, map_sum]
  simp only [entry, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z.val.1]
  · rw [ite_eq_left rfl, map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, MvPolynomial.eval_X, mul_assoc, hw, hv,
      map_mul φ, map_mul φ, map_pow φ, hf, hk, Algebra.smul_def, map_mul, map_pow]
    ac_rfl
  · exact fun k _ hk' => by rw [ite_eq_right (Ne.symm hk'), map_zero, zero_smul]
  · simp

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {P : Coordinates X}
    (B : AffineFrame q P d o)

theorem chart_V (hd : d o = 0) (x : K) :
    letI := (affineGroundConstants q P.V).hom.toAlgebra
    Nonempty (Carrier (B.good hd) (MvPolynomial.eval (fun i : Bool => if i then 1 else x)) ≃ₐ[K]
      specialization K P.f x) := by
  let _ := (affineGroundConstants q P.V).hom.toAlgebra
  obtain ⟨b,hb⟩ := B.basisV
  exact chart_equiv _ P.f B.y B.unitV b hb x _ (fun _ z => z.val.2)
    (fun _ _ => by simp) B.productsV

theorem chart_U (hd : d o = 0) (x : K) :
    letI := (affineGroundConstants q P.U).hom.toAlgebra
    Nonempty (Carrier (B.good hd) (MvPolynomial.eval (fun i : Bool => if i then x else 1)) ≃ₐ[K]
      specialization K P.g x) := by
  let _ := (affineGroundConstants q P.U).hom.toAlgebra
  obtain ⟨b,hb⟩ := B.basisU
  exact chart_equiv _ P.g B.x B.unitU b hb x _ (fun n z => n - (d z.val.1 + z.val.2))
    (fun _ _ => by simp) B.productsU

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
