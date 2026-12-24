import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreContractionBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSquareAverage

/-! The fibre comparison for a four-form requires only the matrix of scalar integrals
with two horizontal coordinate vectors and both vertical coordinate vectors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

open scoped TensorProduct
open Equiv

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

section Coefficients

variable (h : e = d + 1) (V : FiniteCover Q M) (U : FiniteCover P N)
    (D : Subdivision e M N) (β : (realDiagram S).forms 4) (γ : (realDiagram R).forms 2)

def entries (j : Fin N) (x : RealModel d) (a b : Fin (2 * d)) : ℝ :=
  ∑ i, ∫ y, weighted h V D β i j (x, y)
    ![horizontal h a, horizontal h b, vertical h 0, vertical h 1] ∂parameterMeasure

def MatrixTest : Prop :=
  ∀ j, ∀ᵐ x, SummableAt h V D β j x ∧ ∀ a b,
    entries h V D β j x a b = (U.normalized R j).realWeight x *
      γ.val (U.normalized R j).target x
        ![Pi.basisFun ℝ (Fin (2 * d)) a, Pi.basisFun ℝ (Fin (2 * d)) b]

theorem entries_eq (j : Fin N) (x : RealModel d) (hs : SummableAt h V D β j x)
    (a b : Fin (2 * d)) :
    average h V D β j x ![horizontal h a, horizontal h b, vertical h 0, vertical h 1] =
      entries h V D β j x a b :=
  average_apply h V D β j x hs (ContinuousAlternatingMap.apply ℝ (RealModel e) ℝ
    ![horizontal h a, horizontal h b, vertical h 0, vertical h 1])

theorem test_coefficient (ht : MatrixTest h V U D β γ) {q : ℕ} (hd : 2 + q = 2 * d)
    (he : 4 + q = 2 * e) (j : Fin N) :
    ∀ᵐ x, ∀ A : OpenSmoothChartArrows.ModelForm (RealModel d) q,
    (∑ i, ∫ y, localDensity h V D he β i j (x, y) A ∂parameterMeasure) =
      (U.normalized R j).realWeight x *
        actualRealContinuousWedge 2 q (γ.val (U.normalized R j).target x) A
          (fun k => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast hd k)) := by
  filter_upwards [ht j] with x hx
  intro A
  let u := U.normalized R j
  let w := u.realWeight x • γ.val u.target x
  have hγ (a b : Fin (2 * d)) :
      average h V D β j x ![horizontal h a, horizontal h b, vertical h 0, vertical h 1] =
        w ![Pi.basisFun ℝ (Fin (2 * d)) a, Pi.basisFun ℝ (Fin (2 * d)) b] :=
    (entries_eq h V D β j x hx.1 a b).trans (hx.2 a b)
  rw [← average_wedge h V D β he j x hx.1,
    projected_square h hd he _ w (vertical_ext h _ w hγ)]
  unfold w
  rw [map_smul, _root_.smul_apply, ContinuousAlternatingMap.smul_apply]
  rfl

end Coefficients

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
