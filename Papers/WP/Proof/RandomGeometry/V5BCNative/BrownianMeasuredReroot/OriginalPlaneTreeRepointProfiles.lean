import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointClocks

/-! The label difference in one code reads the difference of distances
to the independent mark of the other code, uniformly up to a vanishing error. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree

variable {m : ℕ} (hm : 0 < m) {s t : SignedPlaneTree m}
  (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))
  (i : Fin (m + 2)) (hi : i ≠ 0) (he : send hm g (pointIndexEquiv hm s.1 i) = none)

local notation "S" => visitTime hm (Prod.fst s) i
local notation "C" => contour hm t
local notation "L" => FiniteLabelledContour.contour (C)
local notation "Z" => planeLabelPath hm (scale m) (Prod.fst t)
local notation "D" => distancePath hm (Prod.fst s)

include hi in
theorem point_visit (s : SignedPlaneTree m) :
    point hm s (visitTime hm s.1 i) = pointIndexEquiv hm s.1 i := by
  unfold point vertex
  rw [visitTime_slot]
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ k =>
    rw [pointIndexClock_succ, pointIndexEquiv_succ]
    rfl

include hi he in
private theorem slot_special_error {u v : I} (h : Carries hm g u v) :
    |slotDistance hm s.1 u (S) - scale m * (t.graph hm).dist (point hm t v) none| ≤
      scale m := by
  have h₀ := (point_visit hm i hi s)
  have h₁ : send hm g (point hm s (S)) = none := by rw [h₀, he]
  let x := send hm g (point hm s u)
  let y := point hm t v
  have h₂ : (t.graph hm).dist x y ≤ 1 := h
  have tr (p q r : t.Point) : (t.graph hm).dist p r ≤
      (t.graph hm).dist p q + (t.graph hm).dist q r :=
    (t.contour hm).repointed_successorGraph_connected.dist_triangle
  have ha := tr x y none
  have hb := tr y x none
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at hb
  have h₃ : ((t.graph hm).dist x none : ℝ) ≤ (t.graph hm).dist y none + 1 := by
    exact_mod_cast (show (t.graph hm).dist x none ≤ (t.graph hm).dist y none + 1 by omega)
  have h₄ : ((t.graph hm).dist y none : ℝ) ≤ (t.graph hm).dist x none + 1 := by
    exact_mod_cast (show (t.graph hm).dist y none ≤ (t.graph hm).dist x none + 1 by omega)
  change |scale m * ((s.graph hm).dist (point hm s u) (point hm s (S)) : ℝ) - _| ≤ _
  rw [← send_dist hm g, h₁, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₄ (scale_pos m).le]
  · linarith only [mul_le_mul_of_nonneg_left h₃ (scale_pos m).le]

include hi he in
private theorem label_error {u v : I} (h : Carries hm g u v) :
    |(Z) v - ((D) (u, S) + scale m * ((L).minimum - (1 : ℝ)))| ≤ 8 * scale m := by
  have h₁ := distancePath_error hm s.1 u (S)
  rw [Real.dist_eq, abs_le] at h₁
  have h₂ := abs_le.mp (slot_special_error hm g i hi he h)
  have h₃ : |(Z) v - scale m * (L).label (vertex hm t.1 v)| ≤ scale m :=
    slot_label_error hm t.1 v
  rw [abs_le] at h₃
  have h₄ : ((t.graph hm).dist (point hm t v) none : ℝ) =
      (L).label (vertex hm t.1 v) - ((L).minimum : ℝ) + 1 := by
    exact_mod_cast (L).successorGraph_dist_point (vertex hm t.1 v)
  rw [h₄] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.2, h₃.1],
    by linarith only [h₁.1, h₂.1, h₃.2]⟩

include hi he in
theorem profile_error {u v : I} (h : Carries hm g u v) :
    dist ((Z) v - (Z) 0) ((D) (u, S) - (D) (0, S)) ≤ 16 * scale m := by
  have h₁ := abs_le.mp (label_error hm g i hi he h)
  have h₂ := abs_le.mp (label_error hm g i hi he (carries_root hm g))
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith only [h₁.1, h₂.2]
  · linarith only [h₁.2, h₂.1]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
