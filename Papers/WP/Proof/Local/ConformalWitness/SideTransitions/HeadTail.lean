import Papers.WP.Proof.Local.ConformalWitness.SideTransitions.DeckSides

/-! Actual whole head/tail coverage in the SAME root disk. The terminal
parameter is the proved strictly anti homeomorphism, never guessed as1-t. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.SideTransitions

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.RootSectors
open WP.Geometry.HyperbolicGaussBonnet

/-- A positive original parameter smaller than one half, with its real
radial coordinate strictly inside the given actual disk. -/
theorem exists_small_head_parameter (v : ℂ) (hv : v ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ s : unitInterval, 0 < s ∧ (s : ℝ) < 1 / 2 ∧ (s : ℝ) * ‖v‖ < r := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : 0 < min (1 / 2 : ℝ) (r / ‖v‖) := lt_min (by norm_num) (div_pos hr hn)
  obtain ⟨x, hx0, hxb⟩ := exists_between hb
  have hxhalf : x < 1 / 2 := hxb.trans_le (min_le_left _ _)
  have hxrad : x * ‖v‖ < r := (lt_div_iff₀ hn).mp (hxb.trans_le (min_le_right _ _))
  exact ⟨⟨x, hx0.le, by linarith⟩, hx0, hxhalf, hxrad⟩

/-- The exact original projection point lies in the literal root-disk image
whenever its original Klein coordinate lies in that disk. -/
theorem projection_mem_disk_image (Gamma : SurfaceGroup) (r : ℝ)
    (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) (z : ℍ) (hz : ‖klein z‖ < r) :
    projection Gamma z ∈ range (projection Gamma ∘ diskLift r hB) := by
  let w : ball (0 : ℂ) r := ⟨klein z, by simpa only [mem_ball, dist_zero_right] using hz⟩
  refine ⟨w, congrArg (projection Gamma) (klein_injective ?_)⟩
  exact diskLift_klein r hB w

/-- A genuine original central interval has BOTH complete end portions in
the SAME root-disk image, and both cut points are strictly off its vertex.
The whole inverse-tail parameter and its exact point graph are retained. -/
theorem exists_actual_head_tail (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) (hf : parameterFibers Gamma selfAllowed a a)
    (r : ℝ) (hr : 0 < r) (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) :
    ∃ theta : unitInterval ≃ₜ unitInterval,
      StrictAnti theta ∧ theta 0 = 1 ∧ theta 1 = 0 ∧
      (∀ u, segment a⁻¹ (theta u) = a⁻¹ • segment a u) ∧
      ∃ s t : unitInterval, 0 < s ∧ s < t ∧ t < 1 ∧
        (∀ u, u ≤ s → projectedSegment Gamma a u ∈
          range (projection Gamma ∘ diskLift r hB)) ∧
        (∀ u, t ≤ u → projectedSegment Gamma a u ∈
          range (projection Gamma ∘ diskLift r hB)) ∧
        0 < ‖klein (segment a s)‖ ∧ ‖klein (segment a s)‖ < r ∧
        0 < ‖klein (a⁻¹ • segment a t)‖ ∧ ‖klein (a⁻¹ • segment a t)‖ < r := by
  have hmove := ShortNetwork.selfFibers_mover Gamma hf
  have hv : radialVector a ≠ 0 := fun h => hmove (klein_injective (klein_root.trans h.symm))
  have hvi : radialVector a⁻¹ ≠ 0 := fun h =>
    inverse_mover hmove (klein_injective (klein_root.trans h.symm))
  obtain ⟨theta, hanti, h0, h1, htheta⟩ := exists_inverse_parameter a hmove
  obtain ⟨s, hs, hshalf, hsr⟩ := exists_small_head_parameter (radialVector a) hv r hr
  obtain ⟨w, hw, _, hwr⟩ := exists_small_head_parameter (radialVector a⁻¹) hvi r hr
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let t := max q (theta.symm w)
  have ht1 : t < 1 := by
    apply max_lt (show q < 1 by change (3 / 4 : ℝ) < 1; norm_num)
    by_contra hn
    have hh := hanti.antitone (le_of_not_gt hn)
    rw [Homeomorph.apply_symm_apply, h1] at hh
    exact not_le_of_gt hw hh
  have hst : s < t := by
    have hqt : (q : ℝ) ≤ (t : ℝ) := le_max_left _ _
    change (s : ℝ) < (t : ℝ)
    dsimp only [q] at hqt
    linarith
  have hhead (u : unitInterval) (hu : u ≤ s) : ‖klein (segment a u)‖ < r := by
    rw [klein_segment, norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
    exact (mul_le_mul_of_nonneg_right (show (u : ℝ) ≤ (s : ℝ) from hu) (norm_nonneg _)).trans_lt hsr
  have htail (u : unitInterval) (hu : t ≤ u) : ‖klein (a⁻¹ • segment a u)‖ < r := by
    have hle : theta u ≤ w := by
      have hh := hanti.antitone ((le_max_right q (theta.symm w)).trans hu)
      simpa only [Homeomorph.apply_symm_apply] using hh
    rw [← htheta u, klein_segment, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (theta u).property.1]
    exact (mul_le_mul_of_nonneg_right (show (theta u : ℝ) ≤ (w : ℝ) from hle) (norm_nonneg _)).trans_lt hwr
  refine ⟨theta, hanti, h0, h1, htheta, s, t, hs, hst, ht1, ?_, ?_, ?_,
    hhead s le_rfl, ?_, htail t le_rfl⟩
  · intro u hu
    exact projection_mem_disk_image Gamma r hB (segment a u) (hhead u hu)
  · intro u hu
    have hmem := projection_mem_disk_image Gamma r hB (a⁻¹ • segment a u) (htail u hu)
    have hp := projection_smul Gamma ⟨a⁻¹, Gamma.val.group.inv_mem ha⟩ (segment a u)
    change projection Gamma (a⁻¹ • segment a u) = projection Gamma (segment a u) at hp
    change projection Gamma (segment a u) ∈ _
    rw [← hp]
    exact hmem
  · rw [klein_segment, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    exact mul_pos hs (norm_pos_iff.mpr hv)
  · have hth : 0 < theta t := by
      have hh := hanti ht1
      rwa [h1] at hh
    rw [← htheta t, klein_segment, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (theta t).property.1]
    exact mul_pos hth (norm_pos_iff.mpr hvi)

end WP.V5.Local.ConformalWitness.SideTransitions
