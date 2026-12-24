import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreChartTests

/-! Integration of the weighted four-form takes place in the finite-dimensional space
of alternating tensors. Wedge testing and coordinate evaluation commute with the integral. -/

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
    {D : Subdivision e M N}

abbrev Four (e : ℕ) := OpenSmoothChartArrows.ModelForm (RealModel e) 4

variable (h : e = d + 1) (V : FiniteCover Q M) (D : Subdivision e M N)
    (β : (realDiagram S).forms 4)

def weighted (i : Fin M) (j : Fin N) (z : Column d) : Four e :=
  let B := D.patch i j z.2.1
  let u := V.normalized S i
  B.dom.indicator (fun x =>
    ((B.share (B.fn x) : ℝ) * u.realWeight (B.fn x)) •
      (β.val u.target (B.fn x)).compContinuousLinearMap (B.deriv x))
    (coordinates h (z.1,z.2.2))

def average (j : Fin N) (x : RealModel d) : Four e :=
  ∑ i, ∫ y, weighted h V D β i j (x, y) ∂parameterMeasure

def SummableAt (j : Fin N) (x : RealModel d) : Prop :=
  ∀ i, Integrable (fun y => weighted h V D β i j (x, y)) parameterMeasure

theorem average_apply (j : Fin N) (x : RealModel d) (hs : SummableAt h V D β j x)
    (f : Four e →L[ℝ] ℝ) :
    f (average h V D β j x) =
      ∑ i, ∫ y, f (weighted h V D β i j (x, y)) ∂parameterMeasure := by
  rw [average, map_sum]
  exact Finset.sum_congr rfl fun i _ => (f.integral_comp_comm (hs i)).symm

theorem average_wedge {q : ℕ} (he : 4 + q = 2 * e)
    (j : Fin N) (x : RealModel d) (hs : SummableAt h V D β j x)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) :
    actualRealContinuousWedge 4 q (average h V D β j x)
        (A.compContinuousLinearMap (projection h))
        (fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)) =
    ∑ i, ∫ y, localDensity h V D he β i j (x, y) A ∂parameterMeasure := by
  let a := A.compContinuousLinearMap (projection h)
  let w := fun i => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast he i)
  let f : Four e →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ (RealModel e) ℝ w).comp
    ((actualRealContinuousWedge 4 q).flip a)
  refine (average_apply h V D β j x hs f).trans ?_
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
  change actualRealContinuousWedge 4 q (weighted h V D β i j (x, y)) a w = _
  unfold weighted localDensity
  dsimp only
  by_cases hx : coordinates h (x,y.2) ∈ (D.patch i j y.1).dom
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_smul,
      _root_.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
    rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
