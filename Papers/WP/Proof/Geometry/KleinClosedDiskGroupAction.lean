import Papers.WP.Proof.Geometry.ActualOrderedSidePairing

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Matrix

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual rational Klein formula respects multiplication on the entire closed disk.
The equality is extended from the original H2 action, not assumed at ideal points. -/
theorem kleinAction_mul_closed (g h : GL (Fin 2) ℝ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    kleinAction (g * h) w = kleinAction g (kleinAction h w) := by
  have he : EqOn (kleinAction (g * h)) (fun z => kleinAction g (kleinAction h z))
      (ball (0 : ℂ) 1) := by
    intro z hz
    change kleinAction (g * h) z = kleinAction g (kleinAction h z)
    have hz' : ‖z‖ < 1 := by simpa using hz
    let p : ℍ := ⟨inverseKlein z, inverseKlein_im_pos z hz'⟩
    have hp : klein p = z := klein_inverseKlein z hz'
    rw [← hp, kleinAction_klein, kleinAction_klein, kleinAction_klein, mul_smul]
  have hc : ContinuousOn (fun z => kleinAction g (kleinAction h z)) (closedBall (0 : ℂ) 1) :=
    (continuousOn_kleinAction_closedDisk g).comp'
      (continuousOn_kleinAction_closedDisk h) (kleinAction_maps_closedDisk h)
  apply he.of_subset_closure (continuousOn_kleinAction_closedDisk (g * h)) hc
    ball_subset_closedBall ?_ hw
  rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]

theorem kleinAction_one_closed {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    kleinAction (1 : GL (Fin 2) ℝ) w = w := by
  have he : EqOn (kleinAction (1 : GL (Fin 2) ℝ)) id (ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    let p : ℍ := ⟨inverseKlein z, inverseKlein_im_pos z hz'⟩
    have hp : klein p = z := klein_inverseKlein z hz'
    rw [← hp, kleinAction_klein, one_smul]
    rfl
  apply he.of_subset_closure (continuousOn_kleinAction_closedDisk 1) continuousOn_id
    ball_subset_closedBall ?_ hw
  rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]

theorem slKleinAction_mul_closed (S T : SL(2, ℝ)) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S * T)) w =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) w) := by
  rw [map_mul]
  exact kleinAction_mul_closed _ _ hw

/-- An actual rational deck transformation preserves the finite/ideal distinction. -/
theorem kleinAction_norm_lt_one_iff (g : GL (Fin 2) ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖kleinAction g w‖ < 1 ↔ ‖w‖ < 1 := by
  constructor
  · intro hh
    have hm : kleinAction g w ∈ ball (0 : ℂ) 1 := by simpa using hh
    have hb := kleinAction_mem_ball g⁻¹ hm
    rw [kleinAction_inv_closedDisk g (by simpa using hw)] at hb
    simpa using hb
  · intro hh
    have hb := kleinAction_mem_ball g (by simpa using hh)
    simpa using hb

theorem kleinAction_norm_one_iff (g : GL (Fin 2) ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖kleinAction g w‖ = 1 ↔ ‖w‖ = 1 := by
  constructor
  · intro hh
    have himg := kleinAction_maps_closedDisk g (by simpa using hw)
    have hne := (kleinActionDenom_pos_closed g⁻¹ _ (by simpa using himg)).ne'
    have he := norm_kleinAction_of_norm_one g⁻¹ (kleinAction g w) hne hh
    rwa [kleinAction_inv_closedDisk g (by simpa using hw)] at he
  · intro hh
    exact norm_kleinAction_of_norm_one g w (kleinActionDenom_pos_closed g w hw).ne' hh

end WP.Geometry.HyperbolicGaussBonnet
