import Papers.WP.Proof.Local.MarkedArmPrefix

/-! Moment budgets for a single arm on the good prefix event. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def armStepMean (r : ℕ) := (oneStep (slotPower (r+1))).toReal

theorem path_moment_difference {s : MarkedSpatialShape} {r D : ℕ} {a : ℝ}
    (hs : s.code ∉ badPrefix r D a) {u : List ℕ} (hu : u ∈ s.cylinder.rankPaths)
    (hd : u.length ≤ D) (v : List ℕ) :
    s.pathMoment r u - s.pathMoment r (fork u v) ≤
      (↑(u.length - shared u v) : ℝ) * armStepMean r + 2 * a := by
  have h := shared_left u v
  have h₁ := abs_lt.mp (pathMoment_bound hs u hu hd)
  have h₂ := abs_lt.mp (pathMoment_bound hs (fork u v) (rank_fork hu v)
    (by rw [fork_length]; exact h.trans hd))
  rw [fork_length] at h₂
  rw [Nat.cast_sub h,armStepMean]
  linarith

theorem arm_budget_term {s : MarkedSpatialShape} {r D : ℕ} (hr : 1 ≤ r) {a : ℝ}
    (hs : s.code ∉ badPrefix r D a) {u : List ℕ} (hu : u ∈ s.cylinder.rankPaths)
    (hd : u.length ≤ D) (v : List ℕ) {R L : ℝ} (hR : 1 ≤ R)
    (ha : a ≤ L * R ^ 2) (hdist : (↑(u.length - shared u v) : ℝ) ≤ L * R ^ 2) :
    |R⁻¹| ^ (r+1) * (s.pathMoment r u - s.pathMoment r (fork u v)) ≤
      L * (armStepMean r + 2) := by
  have hR' : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hm : 0 ≤ armStepMean r := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans hdist) (by positivity)
  have hb : s.pathMoment r u - s.pathMoment r (fork u v) ≤ R ^ 2 * (L * (armStepMean r + 2)) :=
    (path_moment_difference hs hu hd v).trans (by
      linarith [mul_le_mul_of_nonneg_right hdist hm])
  have hi := pow_le_pow_of_le_one (inv_nonneg.mpr hR'.le) (inv_le_one_of_one_le₀ hR)
    (by omega : 2 ≤ r + 1)
  rw [abs_of_pos (inv_pos.mpr hR')]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_)
  rw [inv_pow,inv_mul_cancel_left₀ (by positivity)]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
