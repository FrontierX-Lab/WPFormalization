import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedBumps

/-! The two small charts at the omitted points. -/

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


def spanR (n : ℕ) := radius (n+7)
def width (n : ℕ) := 2 * (spanR n)⁻¹

theorem spanR_pos (n : ℕ) : 0 < spanR n := radius_pos _

theorem width_pos (n : ℕ) : 0 < width n :=
  mul_pos two_pos (inv_pos.mpr (spanR_pos n))

theorem width_bound (n : ℕ) : 2 * width n ≤ 1/2 := by
  have h : 8 ≤ spanR n := by simp [spanR, radius]; linarith
  unfold width
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (spanR_pos n)]
  linarith

theorem half_inside : Metric.closedBall (0 : Model 1) (1/2) ⊆ locus := by
  intro z hz
  apply in_chart.mpr
  intro he
  subst z
  norm_num [Metric.mem_closedBall] at hz

def cap (k : Fin 3) (n : ℕ) : Cutoff system :=
  let v := disc 0 _ (width_pos n)
  { target := label k
    support := Metric.closedBall 0 (2 * width n)
    compact := isCompact_closedBall _ _
    inside := (Metric.closedBall_subset_closedBall (width_bound n)).trans half_inside
    weight := v
    smooth := v.contDiff
    nonneg := fun _ => v.nonneg
    supported := fun _ hx => Metric.mem_closedBall.mpr
      (le_of_not_ge fun he => hx (v.zero_of_le_dist he)) }

theorem cap_active (k : Fin 3) (n : ℕ) (h : ‖x‖ ≤ width n) :
    (cap k n).active (label k) x := by
  let v := disc 0 _ (width_pos n)
  have he : (cap k n).weight x = 1 :=
    v.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
  exact ⟨⟨⟨x,(cap k n).supported x (he.trans_ne one_ne_zero)⟩,𝟙 _⟩,he.symm ▸ zero_lt_one⟩

theorem island_full (n : ℕ) (h : ‖x‖ ≤ spanR n) (he : width n ≤ dist x 1) :
    (island (n+7)).weight x = spanR n := by
  let v := disc 0 _ (spanR_pos n)
  let w := disc 1 _ (inv_pos.mpr (spanR_pos n))
  change spanR n * v x * (1 - w x) = _
  rw [v.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right])),
    w.zero_of_le_dist he, sub_zero,mul_one,mul_one]

theorem island_active (n : ℕ) (h : ‖x‖ ≤ spanR n) (he : width n ≤ dist x 1) :
    (island (n+7)).active (label 0) x := by
  have hp := (island_full n h he).symm ▸ spanR_pos n
  exact ⟨⟨⟨x,(island (n+7)).supported x hp.ne'⟩,𝟙 _⟩, hp⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
