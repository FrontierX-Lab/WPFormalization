import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSlices

/-! A fibre chart records the differential of the forgetful map in the chosen base chart.
The target index may change along an actual overlap arrow. -/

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

section Coefficients

variable {p : ℕ} (R : P.Pairs) (U : FiniteCover P N)

def coefficient (h : p = 2 * d) (α : (realDiagram R).forms p)
    (j : Fin N) (x : RealModel d) : ℝ :=
  (U.normalized R j).realWeight x *
    α.val (U.normalized R j).target x (fun i => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast h i))

theorem coefficient_integrable (h : p = 2 * d) (α : (realDiagram R).forms p) (j : Fin N) :
    Integrable (coefficient R U h α j) := by
  let v := U.normalized R j
  let H := realDiagram R
  exact integrable_chartCutoff_coefficient (μ := volume) (H.chartOpen v.target)
      v.smoothReal v.hasCompactSupport (fun _ hx => v.inside (v.tsupportReal hx))
      (α.property.1 v.target) (fun i => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast h i))

end Coefficients

structure FibreCharts (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (U : FiniteCover P N) (V : FiniteCover Q M) (ρ : Measure W) where
  slices : Slices (volume : Measure (RealModel e)) (volume : Measure (RealModel d)) ρ M N
  covers : ∀ i, Function.support (V.normalized S i).realWeight ⊆ slices.region i
  tangent : Fin M → Fin N → RealModel d × W → RealModel e →L[ℝ] RealModel d
  compares : ∀ i j z, slices.jac i j z ≠ 0 →
    (V.normalized S i).realWeight (slices.lift i j z) ≠ 0 →
    ∃ a : Arrow R,
      (realDiagram R).source a = F.onIndex (V.normalized S i).target ∧
      (realDiagram R).target a = (U.normalized R j).target ∧
      F.onChart (V.normalized S i).target (slices.lift i j z) ∈ (realDiagram R).overlap a ∧
      (realDiagram R).arrow a (F.onChart (V.normalized S i).target (slices.lift i j z)) = z.1 ∧
      tangent i j z = (fderiv ℝ ((realDiagram R).arrow a)
        (F.onChart (V.normalized S i).target (slices.lift i j z))).comp
        (fderiv ℝ (F.onChart (V.normalized S i).target) (slices.lift i j z))

namespace FibreCharts

variable (D : FibreCharts F U V ρ) {q : ℕ}

theorem horizontal (α : (realDiagram R).forms q) (i : Fin M) (j : Fin N)
    (z : RealModel d × W) (hj : D.slices.jac i j z ≠ 0)
    (hw : (V.normalized S i).realWeight (D.slices.lift i j z) ≠ 0) :
    (F.pullbackForm α).val (V.normalized S i).target (D.slices.lift i j z) =
      (α.val (U.normalized R j).target z.1).compContinuousLinearMap (D.tangent i j z) := by
  obtain ⟨a, hs, ht, hx, he, hd⟩ := D.compares i j z hj hw
  have ha := (realDiagram R).compatible α a hx
  rw [hs, ht, he] at ha
  rw [F.pullbackForm_apply α _ ((V.normalized S i).inside ((V.normalized S i).supportReal hw)),
    ha, hd]
  rfl

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
