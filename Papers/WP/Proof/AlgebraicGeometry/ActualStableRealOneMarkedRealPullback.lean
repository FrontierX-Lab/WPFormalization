import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedConnection

/-! The real curvature is the pullback of the Hermitian chart curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


variable {f : Frame} (R : (fullPieces f).Pairs) (h : Scaling f)

theorem chern_curvature (m : Hermitian.Metric (line R 0)) :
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

theorem powerConnection_curvature (i : Index normalized) (z : RealModel 1) :
    (powerConnection R h).curvature.val i z =
      (realLineChernForm (Hermitian.form (chartMetric i.1))
        (complexify 1 z)).compContinuousLinearMap
        (complexify 1).toContinuousLinearMap := by
  have hx : z ∈ (realDiagram R).chart i := Set.mem_univ _
  rw [powerConnection,chern_curvature,(changeMap R).pullbackForm_apply _ i hx,
    OpenComplexLineConnection.curvature_apply _ _ ((changeMap R).mapsChart i hx)]
  rw [show (changeMap R).onChart i = complexify 1 by rfl,
    (complexify 1).hasFDerivAt.fderiv]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
