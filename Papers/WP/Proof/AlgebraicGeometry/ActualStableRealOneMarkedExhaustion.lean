import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedMass

/-! A disc exhaustion on one chart shrinks the complementary chart to its special orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

def outer (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 3
def inner (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹

theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer; positivity

theorem inner_pos (n : ℕ) : 0 < inner n := by unfold inner; positivity

theorem balance (n : ℕ) : outer n ^ 2 * inner n ^ 3 = 1 := by
  unfold outer inner
  rw [inv_pow, ← pow_mul, ← pow_mul]
  exact mul_inv_cancel₀ (by positivity)

def exhaustion (n : ℕ) : FiniteCover (fullPieces f) 2 :=
  discs f (outer_pos n) (inner_pos n) (balance n)

theorem outer_top : Tendsto outer atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem inner_zero : Tendsto inner atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).inv_tendsto_atTop

variable (R : (fullPieces f).Pairs)

theorem first_eventually (x : Model 1) :
    ∀ᶠ n in atTop, ((exhaustion f n).normalized R 0).weight x = 1 / 4 := by
  have ht : Tendsto (fun n => ‖x‖ ^ 2 * (2 * inner n) ^ 3) atTop (𝓝 0) := by
    simpa using (((inner_zero.const_mul 2).pow 3).const_mul (‖x‖ ^ 2))
  filter_upwards [outer_top.eventually (eventually_ge_atTop ‖x‖),
    ht.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  change (bump f true _ (outer_pos n)).weight x /
    (exhaustion f n).total R (label true) x = _
  rw [bump_one f true (outer_pos n) hn, FiniteCover.total, Fin.sum_univ_two]
  change 1 / (mass R (bump f true _ (outer_pos n)) (label true) x +
    mass R (bump f false _ (inner_pos n)) (label true) x) = _
  rw [first_mass f R _ x hn, cross_mass_zero f R _ x h, add_zero]

theorem second_eventually (x : Model 1) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, ((exhaustion f n).normalized R 1).weight x = 0 := by
  have ht : Tendsto (fun n => 2 * inner n) atTop (𝓝 0) := by simpa using inner_zero.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
  by_contra he
  have h : x ∈ Metric.closedBall (0 : Model 1) (2 * inner n) :=
    ((exhaustion f n).normalized R 1).supported x he
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact hn.not_ge h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
