import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatPath

/-! Positive-size Dyck contours give strictly positive centered interpolations
inside the unit interval. This identifies the exact circular minimum, including
its continuous interpolation between physical vertices. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring
open scoped unitInterval

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "scale" => (Real.sqrt ((2 * m + 1 : ℕ)))⁻¹
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem grid_height (w : OddBridge m) (k : ℕ) (hk : k ≤ 2 * m + 1) :
    actualMarkedBridgeArityGridHeight w.arityWord k = scale * w.height k := by
  rw [actualMarkedBridgeArityGridHeight, ← actualMarkedBridgeIntegerArityPartialSum_cast,
    arityWord_partial w k hk]

theorem centeredShapePath_apply (q : PlaneShape m) (t : I) :
    centeredShapePath q t = actualMarkedWordArityPath (completed q).arityWord t +
      (t : ℝ) * scale := by
  let w := completed q
  let x := actualMarkedWordArityPath w.arityWord
  have ht₀ : (0 : I) = actualMarkedBridgeArityGridTime (Nat.zero_le (2 * m + 1)) := by
    apply Subtype.ext
    change (0 : ℝ) = ((0 : ℕ) : ℝ) / _
    simp
  have ht₁ : (1 : I) = actualMarkedBridgeArityGridTime (n := 2 * m + 1) le_rfl := by
    apply Subtype.ext
    change (1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) / _
    exact (div_self (by positivity)).symm
  have h₀ : x 0 = 0 := by
    rw [ht₀, show x = actualMarkedWordArityPath w.arityWord from rfl,
      actualMarkedWordArityPath_grid (Nat.succ_pos _), grid_height _ _ (Nat.zero_le _)]
    simp [height]
  have h₁ : x 1 = -scale := by
    rw [ht₁, show x = actualMarkedWordArityPath w.arityWord from rfl,
      actualMarkedWordArityPath_grid (Nat.succ_pos _), grid_height _ _ le_rfl, prefix_terminal]
    simp
  change x t - ((1 - (t : ℝ)) * x 0 + (t : ℝ) * x 1) = x t + _
  rw [h₀, h₁]
  ring

/-- Heights of the original ordered tree are recovered up to one drift term. -/
theorem centeredShapePath_grid (q : PlaneShape m) (i : Slot) :
    centeredShapePath q (actualMarkedBridgeArityGridTime i.isLt.le) =
      scale * ((planeDyckPrefixHeight q.val i.val : ℝ) + time i) := by
  rw [centeredShapePath_apply, actualMarkedWordArityPath_grid (Nat.succ_pos _),
    grid_height _ _ i.isLt.le, completed_height, Int.cast_natCast]
  have he : (actualMarkedBridgeArityGridTime i.isLt.le : ℝ) = time i := by
    simp [actualMarkedBridgeArityGridTime, time]
  rw [he, mul_add, mul_comm _ (time i)]

private theorem completedGrid_nonneg (q : PlaneShape m) (k : ℕ) (hk : k < 2 * m + 1) :
    0 ≤ actualMarkedBridgeArityGridHeight (completed q).arityWord k := by
  rw [grid_height _ _ hk.le, show (completed q).height k = _ from
    completed_height q ⟨k, hk⟩, Int.cast_natCast]
  positivity

/-- The final downstep is the only cell on which the uncentered path may be negative. -/
theorem centeredShapePath_pos (hm : 0 < m) (q : PlaneShape m) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : 0 < centeredShapePath q t := by
  let n := 2 * m + 1
  let u := (n : ℝ) * (t : ℝ)
  let j := ⌊u⌋₊
  let θ := u - (j : ℝ)
  have hj₀ : (j : ℝ) ≤ u := Nat.floor_le (by unfold u; positivity)
  have hlt : u < (n : ℝ) := mul_lt_of_lt_one_right (by unfold n; positivity) ht₁
  have hj : j < 2 * m + 1 := by exact_mod_cast hj₀.trans_lt hlt
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr hj₀
  have hθ₁ : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one u)).le
  have h : ((2 * m + 1 : ℕ) : ℝ) * (t : ℝ) = (j : ℝ) + θ := (add_sub_cancel _ _).symm
  rw [centeredShapePath_apply, actualMarkedWordArityPath_between_grids _ _ hθ₀ hθ₁ h, add_assoc]
  apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ₁) (completedGrid_nonneg q j hj))
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with he | he
  · have hθt : θ < (t : ℝ) := by
      have he' : (j : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast he
      have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      rw [← he', add_mul, one_mul] at h
      linarith [mul_lt_of_lt_one_right hj' ht₁]
    rw [show j + 1 = 2 * m + 1 from he, grid_height _ _ le_rfl, prefix_terminal,
      Int.cast_neg, Int.cast_one]
    convert mul_pos (sub_pos.mpr hθt) (show 0 < scale by positivity) using 1
    ring
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hθ₀ (completedGrid_nonneg q _ he))
      (mul_pos ht₀ (by positivity))

/-- The minimum is unique even among all points of the time circle. -/
theorem rootedPath_strict (hm : 0 < m) (w : OddBridge m) (v : AddCircle (1 : ℝ))
    (hv : v ≠ w.rootedPath.2) :
    actualArityBridgePeriodic w.rootedPath.1 w.rootedPath.2 <
      actualArityBridgePeriodic w.rootedPath.1 v := by
  let a := AddCircle.equivIco (1 : ℝ) 0 (v - w.rootedPath.2)
  have ha : (a : ℝ) < 1 := by simpa only [zero_add] using a.property.2
  let t : I := ⟨a.val, a.property.1, ha.le⟩
  have ht : ((t : ℝ) : AddCircle (1 : ℝ)) = v - w.rootedPath.2 := AddCircle.coe_equivIco
  have ht₀ : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.property.1
    intro he
    apply hv
    rw [← he, AddCircle.coe_zero] at ht
    exact sub_eq_zero.mp ht.symm
  have hp := centeredShapePath_pos hm (vervaat m w).1 t ht₀ ha
  rw [← rootedPath_rotate] at hp
  change 0 < actualArityBridgePeriodic w.rootedPath.1
    (w.rootedPath.2 + (t : ℝ)) - actualArityBridgePeriodic w.rootedPath.1 w.rootedPath.2 at hp
  rw [ht, add_sub_cancel] at hp
  exact sub_pos.mp hp

theorem rootedPath_attach (hm : 0 < m) (w : OddBridge m) :
    actualArityBridgeAttachMinimum w.rootedPath.1 = w.rootedPath := by
  refine Prod.ext rfl ?_
  change actualArityBridgeCircularMinimum w.rootedPath.1 = w.rootedPath.2
  by_contra h
  exact (not_lt.mpr (actualArityBridgeCircularMinimum_minimizes _ _)) (w.rootedPath_strict hm _ h)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
