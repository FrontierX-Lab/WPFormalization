import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedOrdinary

/-! Compactly supported weights exhausting the punctured affine patch. -/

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


theorem in_chart : x ∈ locus ↔ x ≠ 1 := by
  constructor
  · intro h he
    exact h (congrFun he 0)
  · intro h he
    apply h
    funext j
    rw [Subsingleton.elim j 0]
    exact he

def radius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def disc (x : Model 1) (r : ℝ) (hr : 0 < r) : ContDiffBump x :=
  ⟨r,2*r,hr,by linarith⟩

def island (n : ℕ) : Cutoff system :=
  let r := radius n
  let v := disc 0 r (radius_pos n)
  let w := disc 1 r⁻¹ (inv_pos.mpr (radius_pos n))
  { target := label 0
    support := Metric.closedBall 0 (2*r) ∩ (Metric.ball 1 r⁻¹)ᶜ
    compact := (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
    inside := fun x hx => in_chart.mpr fun e => hx.2
      (e.symm ▸ Metric.mem_ball_self (inv_pos.mpr (radius_pos n)))
    weight := fun x => r * v x * (1 - w x)
    smooth := (contDiff_const.mul v.contDiff).mul (contDiff_const.sub w.contDiff)
    nonneg := fun _ => mul_nonneg (mul_nonneg (radius_pos n).le v.nonneg)
      (sub_nonneg.mpr w.le_one)
    supported := by
      intro x h
      constructor
      · exact Metric.mem_closedBall.mpr (le_of_not_ge fun he => h (by
          rw [v.zero_of_le_dist he,mul_zero,zero_mul]))
      · intro he
        exact h (by rw [w.one_of_mem_closedBall (Metric.ball_subset_closedBall he),sub_self,
          mul_zero]) }

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem plateau (hx : x ∈ locus) :
    ∀ᶠ n in atTop, (island n).weight x = radius n := by
  have ht : Tendsto (fun n => 2 * (radius n)⁻¹) atTop (𝓝 0) := by
    simpa using radius_top.inv_tendsto_atTop.const_mul 2
  filter_upwards [radius_top.eventually (eventually_ge_atTop ‖x‖),
    ht.eventually (gt_mem_nhds (dist_pos.mpr (in_chart.mp hx)))] with n hn he
  let v := disc 0 _ (radius_pos n)
  let w := disc 1 _ (inv_pos.mpr (radius_pos n))
  change radius n * v x * (1 - w x) = _
  rw [v.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right])),
    w.zero_of_le_dist he.le, sub_zero,mul_one,mul_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
