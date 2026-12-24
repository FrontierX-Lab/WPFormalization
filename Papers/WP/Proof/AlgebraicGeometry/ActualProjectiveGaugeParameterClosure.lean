import Papers.WP.Proof.AlgebraicGeometry.ActualPowerMatrixCoordinateRing
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalParameterClosure

/-! The actual parameter closure of the gauge-normalized field matrices. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {n : ℕ} {Ω : Type}

/-- The literal forward and inverse matrices in a chosen degree. -/
abbrev ActualInverseMatrixCoordinates (T : Type) [CommRing T] (n : ℕ) :=
  {p : Matrix (Fin n) (Fin n) T × Matrix (Fin n) (Fin n) T //
    p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}

private abbrev C := actualPowerMatrixCoordinateRing K n n

variable (M : Ω → ActualInverseMatrixCoordinates K n)

/-- Each original marked automorphism's matrix pair is an actual coordinate-ring point. -/
def actualProjectiveGaugeParameterTest (x : Ω) : C (K := K) (n := n) →ₐ[K] K :=
  (actualPowerMatrixCoordinateRing_points K n n).symm (M x)

/-- Take the actual affine closure of the selected original matrix parameters. -/
abbrev actualProjectiveGaugeParameterClosure :=
  actualRationalParameterClosure (actualProjectiveGaugeParameterTest M)

private abbrev J := actualRationalParameterClosureIdeal (actualProjectiveGaugeParameterTest M)
private abbrev Q := Ideal.Quotient.mkₐ K (J M)
private abbrev D := actualProjectiveGaugeParameterClosure M

/-- Literal evaluation of the universal matrix pair at an arbitrary parameter point. -/
def actualProjectiveGaugeParameterMatrix {T : Type} [CommRing T] [Algebra K T]
    (t : D M →ₐ[K] T) : ActualInverseMatrixCoordinates T n :=
  actualPowerMatrixCoordinateRing_points K n n (t.comp (Q M))

/-- The original matrix point on the same affine closure. -/
abbrev actualProjectiveGaugeParameterClosureTest (x : Ω) : D M →ₐ[K] K :=
  actualRationalParameterClosurePoint (actualProjectiveGaugeParameterTest M) x

/-- Parameter tests give back exactly the original forward and inverse matrices. -/
theorem actualProjectiveGaugeParameterMatrix_of_test (x : Ω) :
    actualProjectiveGaugeParameterMatrix M (actualProjectiveGaugeParameterClosureTest M x) = M x :=
  (actualPowerMatrixCoordinateRing_points K n n).apply_symm_apply (M x)

/-- A genuine change of parameter ring changes both matrices entry by entry. -/
theorem actualProjectiveGaugeParameterMatrix_comp {S T : Type} [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T] (s : D M →ₐ[K] S) (t : S →ₐ[K] T) :
    (actualProjectiveGaugeParameterMatrix M (t.comp s)).val =
      ((actualProjectiveGaugeParameterMatrix M s).val.1.map t,
        (actualProjectiveGaugeParameterMatrix M s).val.2.map t) := by
  exact Prod.ext (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl)

/-- A normalized entry stays equal to one on the same universal parameter closure. -/
theorem actualProjectiveGaugeParameterMatrix_gauge (i j : Fin n)
    (h : ∀ x, (M x).val.1 i j = 1) :
    (actualProjectiveGaugeParameterMatrix M (AlgHom.id K (D M))).val.1 i j = 1 := by
  let m := (actualProjectiveGaugeParameterMatrix M (AlgHom.id K (D M))).val.1 i j
  have hz : m - 1 = 0 := by
    apply actualRationalParameterClosurePoint_zero (actualProjectiveGaugeParameterTest M)
    intro x
    let t := actualProjectiveGaugeParameterClosureTest M x
    have ht := congrArg (fun v : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K =>
      v.1 i j)
      (actualProjectiveGaugeParameterMatrix_comp M (AlgHom.id K (D M)) t)
    change (actualProjectiveGaugeParameterMatrix M t).val.1 i j = t m at ht
    rw [map_sub, map_one]
    change t m - 1 = 0
    rw [← ht, actualProjectiveGaugeParameterMatrix_of_test, h, sub_self]
  exact sub_eq_zero.mp hz

/-- The actual affine matrix-parameter closure is still of finite type over the original field. -/
theorem actualProjectiveGaugeParameterClosure_finiteType :
    Algebra.FiniteType K (D M) := by
  let : Algebra.FinitePresentation K (C (K := K) (n := n)) :=
    actualPowerMatrixCoordinateRing_finitePresentation K n n
  exact actualRationalParameterClosure_finiteType (actualProjectiveGaugeParameterTest M)

end WP.AlgebraicGeometry.MarkedCurves
