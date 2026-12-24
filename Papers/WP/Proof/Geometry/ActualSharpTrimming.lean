import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmingConductance

/-! Optimal edgewise bound and the scope of the error term in Lemma M.2. -/
noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

/-- Sharp at the longest admissible edge. Only the original positive lengths are required. -/
theorem sharp_conductance_envelope {x δ b : ℝ} (hx : 0 < x) (hδ : x ≤ δ) (hb : δ < b) :
    x / Real.pi ≤ conductance x (physicalTrimmingRadius x b) ∧
    conductance x (physicalTrimmingRadius x b) ≤
      (x / Real.pi) * (Real.pi / fullResistance (physicalTrimmingRadius δ b)) ∧
    conductance δ (physicalTrimmingRadius δ b) =
      (δ / Real.pi) * (Real.pi / fullResistance (physicalTrimmingRadius δ b)) := by
  have hδp := hx.trans_le hδ
  have hxp := hδ.trans_lt hb
  have hi := fullResistance_pos _ (physicalTrimmingRadius_pos x b hx hxp)
  have hj := fullResistance_pos _ (physicalTrimmingRadius_pos δ b hδp hb)
  have hπ : fullResistance (physicalTrimmingRadius x b) ≤ Real.pi := by
    rw [fullResistance_at_trimming_complement x b hx hxp]
    exact sub_le_self _ (mul_nonneg (by norm_num)
      (Real.arctan_nonneg.mpr (div_nonneg hx.le (Real.sqrt_nonneg _))))
  have hmono : fullResistance (physicalTrimmingRadius δ b) ≤
      fullResistance (physicalTrimmingRadius x b) := by
    rw [fullResistance_at_physical_trimming _ _ hδp hb.le,
      fullResistance_at_physical_trimming _ _ hx hxp.le]
    refine mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone ?_) (by norm_num)
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hx hδ).trans ?_
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hx.le
  have hp := Real.pi_pos
  unfold conductance
  refine ⟨div_le_div_of_nonneg_left hx.le hi hπ, ?_, ?_⟩
  · rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
    exact div_le_div_of_nonneg_left hx.le hj hmono
  · rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

/-- A constant valid throughout the entire open interval would fail even with b held fixed. -/
theorem conductance_not_linear_at_top {b : ℝ} (hb : 0 < b) (C : ℝ) (hC : 0 ≤ C) :
    ∃ x : ℝ, 0 < x ∧ x < b ∧
      (x / Real.pi) * (1 + C * (x / b)) < conductance x (physicalTrimmingRadius x b) := by
  let I := fun x : ℝ ↦ 2 * Real.arctan (Real.sqrt (b ^ 2 - x ^ 2) / x)
  have h : ContinuousAt (fun x ↦ (1 + C) * I x) b := by
    unfold I
    fun_prop (disch := exact hb.ne')
  have hlim : ∀ᶠ x in 𝓝[<] b, (1 + C) * I x < Real.pi := by
    apply (h.continuousWithinAt (s := Iio b)).eventually (p := fun y ↦ y < Real.pi)
    exact gt_mem_nhds (by simpa [I] using Real.pi_pos)
  have hlow : ∀ᶠ x in 𝓝[<] b, 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hb)
  have hhi : ∀ᶠ x in 𝓝[<] b, x < b := self_mem_nhdsWithin
  obtain ⟨x, hx', hxb', hxI⟩ := (hlow.and (hhi.and hlim)).exists
  have hi := fullResistance_pos _ (physicalTrimmingRadius_pos x b hx' hxb')
  rw [fullResistance_at_physical_trimming _ _ hx' hxb'.le] at hi
  have hratio : 1 + C * (x / b) ≤ 1 + C := by
    have hh := mul_le_mul_of_nonneg_left ((div_lt_one hb).mpr hxb').le hC
    rw [mul_one] at hh
    exact add_le_add le_rfl hh
  have hpi := (mul_le_mul_of_nonneg_right hratio (show 0 ≤ I x from hi.le)).trans_lt hxI
  refine ⟨x, hx', hxb', ?_⟩
  unfold conductance
  rw [fullResistance_at_physical_trimming _ _ hx' hxb'.le]
  apply (lt_div_iff₀ hi).mpr
  rw [mul_assoc, div_mul_eq_mul_div]
  apply (div_lt_iff₀ Real.pi_pos).mpr
  exact mul_lt_mul_of_pos_left hpi hx'

end WP.V5.Stage1.FermiCollar
