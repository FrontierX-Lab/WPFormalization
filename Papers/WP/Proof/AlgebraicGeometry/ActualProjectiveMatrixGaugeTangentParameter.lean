import Papers.WP.Proof.AlgebraicGeometry.ActualPowerMatrixCoordinateRing
import Mathlib.Algebra.DualNumber

/-! A true vanishing first-order matrix determines the entire inverse-matrix parameter point. -/

noncomputable section
set_option autoImplicit false

open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {n : ℕ}

private abbrev C := actualPowerMatrixCoordinateRing K n n
private abbrev Jq (J : Ideal (C (K := K) (n := n))) := Ideal.Quotient.mkₐ K J

/-- The actual forward matrix read from a quotient of the inverse-matrix ring. -/
def actualProjectiveGaugeForwardMatrix (J : Ideal (C (K := K) (n := n)))
    {T : Type} [CommRing T] [Algebra K T] (p : (C ⧸ J) →ₐ[K] T) : Matrix (Fin n) (Fin n) T :=
  (actualPowerMatrixCoordinateRing_points K n n (p.comp (Jq J))).val.1

private theorem forwardMatrix_entry (J : Ideal (C (K := K) (n := n)))
    {T : Type} [CommRing T] [Algebra K T] (p : (C ⧸ J) →ₐ[K] T) (i j : Fin n) :
    actualProjectiveGaugeForwardMatrix J p i j =
      p (Jq J ((actualPowerMatrixCoordinateRing_points K n n (AlgHom.id K C)).val.1 i j)) := rfl

/-- For any actual quotient imposing the original marked and gauge equations,
the whole dual-number point is constant when its forward displacement is zero. -/
theorem actualProjectiveGaugeTangent_eq_const (J : Ideal (C (K := K) (n := n)))
    (p : (C ⧸ J) →ₐ[K] K) (x : (C ⧸ J) →ₐ[K] K[ε])
    (hReduction : ∀ a, (x a).fst = p a)
    (hDisplacement : ∀ i j, (actualProjectiveGaugeForwardMatrix J x i j).snd = 0) :
    x = (Algebra.ofId K K[ε]).comp p := by
  let f := x.comp (Jq J)
  let g := ((Algebra.ofId K K[ε]).comp p).comp (Jq J)
  let b := actualPowerMatrixCoordinateRing_points K n n f
  let c := actualPowerMatrixCoordinateRing_points K n n g
  have hM : b.val.1 = c.val.1 := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · change (actualProjectiveGaugeForwardMatrix J x i j).fst =
        (actualProjectiveGaugeForwardMatrix J ((Algebra.ofId K K[ε]).comp p) i j).fst
      rw [forwardMatrix_entry, forwardMatrix_entry]
      exact hReduction _
    · exact hDisplacement i j
  have hN : b.val.2 = c.val.2 := calc
    b.val.2 = b.val.2 * (c.val.1 * c.val.2) := by rw [c.property.1, mul_one]
    _ = (b.val.2 * b.val.1) * c.val.2 := by rw [hM, mul_assoc]
    _ = c.val.2 := by rw [b.property.2, one_mul]
  have hb : b = c := Subtype.ext (Prod.ext hM hN)
  have hfg := (actualPowerMatrixCoordinateRing_points K n n).injective hb
  apply Ideal.Quotient.algHom_ext K
  exact hfg

end WP.AlgebraicGeometry.MarkedCurves
