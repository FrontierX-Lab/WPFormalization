import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedRealPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedIntegral

/-! The standard Fubini–Study density on the first affine patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces
variable {i j : Index copies} {x y : Model 1}


open OneMarked WP.Geometry.FubiniStudy MeasureTheory
variable (R : system.Pairs)

theorem first_curvature (x : Model 1) (v : Fin 2 → Model 1)
    (hv : OneMarked.coord ∘ v = ![1, Complex.I]) :
    realLineChernForm (Hermitian.form (fun y : Model 1 => frameWeight (y 0))) x v =
      fsDensity (x 0) := by
  have hd := connectionForm_contDiff.differentiable (by simp) (OneMarked.coord x)
  have ht : ContDiffAt ℝ 2 OneMarked.coord x := OneMarked.coord.contDiff.contDiffAt
  have hp := extDeriv_pullback hd ht (by simp)
  have h : Hermitian.form (fun y : Model 1 => frameWeight (y 0)) = fun y =>
      (connectionForm (OneMarked.coord y)).compContinuousLinearMap
        (fderiv ℝ OneMarked.coord y) := by
    funext y
    rw [OneMarked.coord.hasFDerivAt.fderiv]
    exact first_form y
  change realChernCoefficient (extDeriv (Hermitian.form
    (fun y : Model 1 => frameWeight (y 0))) x v) = _
  rw [h,hp,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    OneMarked.coord.hasFDerivAt.fderiv,hv,realChernCoefficient_apply,normalized_curvature_density]
  rfl

def connection : OpenComplexLineConnection (realDiagram R)
    ((realMarked R).line 0 (realFrames R 0)) :=
  chern R 0 (metric R)

theorem metric_curvature (m : Hermitian.Metric (line R 0)) :
    (chern R 0 m).curvature =
      (changeMap R).pullbackForm (m.connection (fun a => a.branch.analytic)
        (change_holomorphic R 0)).curvature := by
  let a := m.connection (fun a => a.branch.analytic) (change_holomorphic R 0)
  let D := (changeMap R).pullbackLineConnection a
  have cast {L : OpenComplexLineFrames (realDiagram R)}
      (e : (changeMap R).pullbackLineFrames (line R 0) = L) :
      (Eq.mpr (congrArg (OpenComplexLineConnection (realDiagram R)) e.symm) D).curvature =
        D.curvature := by
    subst L
    rfl
  exact (cast (change_real R 0)).trans ((changeMap R).curvature_pullbackLineConnection a)


def density (z : RealModel 1) := fsDensity (complexify 1 z 0)

theorem density_integral : (∫ z, density z) = 1 := by
  unfold density
  simp_rw [← scalarCoordinates_apply]
  exact (scalarCoordinates_preserving.integral_comp' fsDensity).trans integral_fsDensity

theorem density_integrable : Integrable density := by
  by_contra h
  have h₀ := integral_undef h
  rw [density_integral] at h₀
  exact one_ne_zero h₀

theorem connection_density (z : RealModel 1) (hz : complexify 1 z ∈ locus) :
    (connection R).curvature.val (label 0) z (Pi.basisFun ℝ (Fin 2)) = density z := by
  have hx : z ∈ (realDiagram R).chart (label 0) := hz
  rw [connection,metric_curvature,(changeMap R).pullbackForm_apply _ _ hx,
    OpenComplexLineConnection.curvature_apply _ _ ((changeMap R).mapsChart _ hx)]
  rw [show (changeMap R).onChart (label 0) = complexify 1 by rfl,
    (complexify 1).hasFDerivAt.fderiv,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : (metric R).normSq (label 0) = (fun y : Model 1 => frameWeight (y 0)) := by
    change (fun y : Model 1 => weight (which (label 0)) (y 0)) = _
    rw [which_label]
    rfl
  change realLineChernForm (Hermitian.form ((metric R).normSq (label 0)))
    (complexify 1 z) ((complexify 1).toContinuousLinearMap ∘ ⇑(Pi.basisFun ℝ (Fin 2))) = _
  rw [h]
  exact first_curvature (complexify 1 z) _ complexify_basis_one

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
