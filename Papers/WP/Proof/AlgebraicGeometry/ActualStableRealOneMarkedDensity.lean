import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedRealPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedPowerCurvature

/-! Integrating the normalized cotangent density on the actual two Weierstrass charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


open MeasureTheory
variable (hr : 2 < 2 * (1 : ℕ) + 1)
variable {f : Frame} (R : (fullPieces f).Pairs) (h : Scaling f)

theorem curvature_density (i : Index normalized) (z : RealModel 1) :
    (powerConnection R h).curvature.val i z (Pi.basisFun ℝ (Fin 2)) =
      normalizedCotangentPowerDensity (if i.1 then 2 else 3) (complexify 1 z 0) := by
  rw [powerConnection_curvature, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact chartMetric_curvature i.1 (complexify 1 z) _ complexify_basis_one

variable {N : ℕ} (U : (fullPieces f).FiniteCover N)

theorem pair_density :
    U.pair R (powerConnection R h).firstChernQuotient =
      ∑ k, ∫ z : RealModel 1, (U.normalized R k).realWeight z *
        normalizedCotangentPowerDensity (if (U.piece k).target.1 then 2 else 3)
          (complexify 1 z 0) := by
  let c := powerConnection R h
  refine (U.pair_mk R ⟨c.curvature,c.differential_curvature⟩).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg ((U.normalized R k).realWeight z * ·)
    (curvature_density R h (U.piece k).target z)

include h in
theorem actual_density :
    Joint.actualMixed hr 0 (fun _ => 1) =
      ∑ k, ∫ z : RealModel 1, (U.normalized R k).realWeight z *
        normalizedCotangentPowerDensity (if (U.piece k).target.1 then 2 else 3)
          (complexify 1 z 0) :=
  (Joint.actual_one_pair hr R normalized_atlas U (powerConnections R h)).trans
    (pair_density R h U)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
