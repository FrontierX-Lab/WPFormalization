import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCharts

/-! The coefficient of fibre integration acts on a single alternating tensor at a point.
No compatibility, closedness or extension of the test tensor is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {W : Type} [MeasurableSpace W] {ρ : Measure W}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

namespace FibreCharts

variable (D : FibreCharts F U V ρ) {p q : ℕ}

def density (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (i : Fin M) (j : Fin N) (z : RealModel d × W)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) : ℝ :=
  (D.slices.jac i j z : ℝ) * ((V.normalized S i).realWeight (D.slices.lift i j z) *
    actualRealContinuousWedge p q
      (β.val (V.normalized S i).target (D.slices.lift i j z))
      (A.compContinuousLinearMap (D.tangent i j z))
      (fun k => Pi.basisFun ℝ (Fin (2 * e)) (Fin.cast h k)))

def moment (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (j : Fin N) (x : RealModel d) (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) : ℝ :=
  ∑ i, ∫ y, D.density h β i j (x,y) A ∂ρ

theorem pushed (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (α : (realDiagram R).forms q) (j : Fin N) (x : RealModel d) :
    (∑ i, D.slices.push i j
      (coefficient S V h ((realDiagram S).wedge β (F.pullbackForm α)) i) x) =
    D.moment h β j x (α.val (U.normalized R j).target x) := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
  let z := (x,y)
  change (D.slices.jac i j z : ℝ) * coefficient S V h
    ((realDiagram S).wedge β (F.pullbackForm α)) i (D.slices.lift i j z) = _
  unfold density coefficient
  rw [OpenSmoothChartArrows.wedge_apply]
  by_cases hj : D.slices.jac i j z = 0
  · simp [← show z = (x,y) from rfl, hj]
  by_cases hw : (V.normalized S i).realWeight (D.slices.lift i j z) = 0
  · simp only [← show z = (x,y) from rfl, hw, zero_mul]
  rw [D.horizontal α i j z hj hw]

theorem push_integral [SFinite ρ] (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (α : (realDiagram R).forms q) :
    (∑ i, ∫ z, coefficient S V h ((realDiagram S).wedge β (F.pullbackForm α)) i z) =
    ∑ j, ∫ x, D.moment h β j x (α.val (U.normalized R j).target x) := by
  let b := (realDiagram S).wedge β (F.pullbackForm α)
  have hs (i : Fin M) (z : RealModel e) (hz : z ∉ D.slices.region i) :
      coefficient S V h b i z = 0 := by
    have hu : (V.normalized S i).realWeight z = 0 := by
      by_contra hh
      exact hz (D.covers i hh)
    rw [coefficient, hu, zero_mul]
  rw [D.slices.sum_push (coefficient S V h b) (coefficient_integrable S V h b) hs]
  exact Finset.sum_congr rfl fun j _ =>
    integral_congr_ae (Eventually.of_forall fun x => D.pushed h β α j x)

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
