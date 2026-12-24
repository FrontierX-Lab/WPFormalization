import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedDensity

/-! Integrable bounds on the two shrinking charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces MeasureTheory
variable {i j : Index copies} {x y : Model 1}


local notation "ι₀" => label 0
variable (R : system.Pairs)

def capped (k : Fin 3) (z : RealModel 1) :=
  (cap k 0).realWeight z * (connection R).curvature.val (label k) z (Pi.basisFun ℝ (Fin 2))

theorem capped_integrable (k : Fin 3) : Integrable (capped R k) := by
  let v := cap k 0
  exact integrable_chartCutoff_coefficient (μ := volume) ((realDiagram R).chartOpen v.target)
    v.smoothReal v.hasCompactSupport (fun _ hx => v.inside (v.tsupportReal hx))
    ((connection R).curvature.property.1 v.target) (Pi.basisFun ℝ (Fin 2))

theorem side_equal (k : Fin 3) (hk : k ≠ 0) :
    ∀ᶠ n in atTop, (∫ z, ((cover n).normalized R k).realWeight z * capped R k z) =
      integral R k n := by
  filter_upwards [widths.eventually (gt_mem_nhds (width_pos 0))] with n hn
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : ((cover n).normalized R k).realWeight z = 0
  · rw [e,zero_mul,zero_mul]
  have he := ((cover n).normalized R k).supported (complexify 1 z) e
  have hb : complexify 1 z ∈ Metric.closedBall (0 : Model 1) (2 * width n) := by
    fin_cases k
    · exact False.elim (hk rfl)
    · exact he
    · exact he
  let v := disc 0 _ (width_pos 0)
  have hv : (cap k 0).realWeight z = 1 :=
    v.one_of_mem_closedBall (Metric.closedBall_subset_closedBall hn.le hb)
  rw [capped,hv,one_mul]

theorem side_limit (k : Fin 3) (hk : k ≠ 0) :
    Tendsto (integral R k) atTop (𝓝 0) := by
  have h := limit_weight R k 0 (capped R k) (capped_integrable R k)
    (fun _ hn _ => side_eventually R k hk hn)
  rw [zero_mul] at h
  exact h.congr' (side_equal R k hk)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
