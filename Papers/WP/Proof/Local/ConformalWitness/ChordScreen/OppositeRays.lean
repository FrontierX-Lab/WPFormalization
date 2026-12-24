import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.AxisChordRange
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.AlternatingWitness

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.BasedLoops
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Positive coefficients at an actual interior point force opposite unit
vectors. This is ordinary vector algebra, with both nonzero proofs explicit. -/
theorem normalized_opposite_of_positive_combo {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (k l : ℝ) (hk : 0 < k) (hl : 0 < l) (he : k • v + l • w = 0) :
    ‖v‖⁻¹ • v = -(‖w‖⁻¹ • w) := by
  have he' : k • v = -(l • w) := eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm he'
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hk, abs_of_pos hl] at hn
  have hnv := norm_ne_zero_iff.mpr hv
  have hnw := norm_ne_zero_iff.mpr hw
  apply smul_right_injective ℂ (mul_ne_zero hk.ne' hnv)
  change (k * ‖v‖) • (‖v‖⁻¹ • v) = (k * ‖v‖) • (-(‖w‖⁻¹ • w))
  have hleft : (k * ‖v‖) * ‖v‖⁻¹ = k := by rw [mul_assoc, mul_inv_cancel₀ hnv, mul_one]
  have hright : (k * ‖v‖) * ‖w‖⁻¹ = l := by rw [hn, mul_assoc, mul_inv_cancel₀ hnw, mul_one]
  rw [smul_smul, smul_neg, smul_smul, hleft, hright]
  exact he'

/-- The FOUR actual endpoint directions are not chosen tangent labels. For
each original positive-period rooted axis, the actual inverse endpoint has
the opposite normalized Klein direction, with both endpoint vectors nonzero. -/
theorem positive_axis_opposite_rays (a : PSL2) (c : ℝ → ℍ) (hc : Isometry c)
    (P : ℝ) (hp : 0 < P) (h0 : c 0 = UpperHalfPlane.I)
    (ht : ∀ r : ℝ, a • c r = c (r + P)) :
    radialVector a ≠ 0 ∧ radialVector a⁻¹ ≠ 0 ∧
      radialDirection a⁻¹ = -radialDirection a := by
  have hP : c P = a • UpperHalfPlane.I := by
    simpa only [zero_add, h0] using (ht 0).symm
  have hmP : c (-P) = a⁻¹ • UpperHalfPlane.I := by
    have hh := congrArg (fun z : ℍ => a⁻¹ • z) (ht (-P))
    simpa only [inv_smul_smul, neg_add_cancel, h0] using hh
  have hkI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom]
  have hv : radialVector a ≠ 0 := by
    intro hz
    have hh : c P = c 0 := by
      apply klein_injective
      rw [hP, h0, hkI]
      exact hz
    exact hp.ne' (hc.injective hh)
  have hw : radialVector a⁻¹ ≠ 0 := by
    intro hz
    have hh : c (-P) = c 0 := by
      apply klein_injective
      rw [hmP, h0, hkI]
      exact hz
    exact (neg_ne_zero.mpr hp.ne') (hc.injective hh)
  have hr := positive_axis_chord_range a c hc P hp ht (-P) P (by linarith)
  have hmem : c 0 ∈ range (kleinSegment (c (-P)) (c P)) :=
    hr.subset ⟨0, mem_uIcc_of_le (by linarith) hp.le, rfl⟩
  obtain ⟨t, ht'⟩ := hmem
  have he : (1 - (t : ℝ)) • radialVector a⁻¹ + (t : ℝ) • radialVector a = 0 := by
    have hh := congrArg klein (ht'.trans h0)
    simpa only [klein_kleinSegment, hmP, hP, hkI, radialVector] using hh
  have htp : 0 < (t : ℝ) := by
    by_contra h
    have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt h) t.property.1
    have hh : radialVector a⁻¹ = 0 := by simpa only [ht0, sub_zero, one_smul, zero_smul, add_zero] using he
    exact hw hh
  have ht1 : (t : ℝ) < 1 := by
    by_contra h
    have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt h)
    have hh : radialVector a = 0 := by simpa only [ht1, sub_self, zero_smul, one_smul, zero_add] using he
    exact hv hh
  exact ⟨hv, hw, normalized_opposite_of_positive_combo hw hv
    (1 - (t : ℝ)) (t : ℝ) (by linarith) htp he⟩

end WP.V5.Local.ConformalWitness.ChordScreen
