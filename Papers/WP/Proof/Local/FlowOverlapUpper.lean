import Papers.WP.Proof.Local.FlowShearMeasure

/-! Uniform upper bound for an overlap of two compact frame windows. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

theorem compact_dn_bound {K : Set PSL2} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, dn s ∈ K → |s| ≤ C := by
  let f : PSL2 → ℝ := fun g => ((turn * g * turn) • UpperHalfPlane.I).re
  have hf : Continuous f := UpperHalfPlane.continuous_re.comp
    ((continuous_const.mul continuous_id |>.mul continuous_const).smul continuous_const)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C, by positivity, fun s hs => le_trans ?_ (le_max_right _ _)⟩
  have h : f (dn s) = -s := by
    dsimp only [f]
    rw [turn_dn, mul_assoc, turn_mul_turn, mul_one, up,
      WP.V5.RootedHolonomy.psl_mk_smul, AxisClassification.unipotent_smul]
    simp
  simpa only [h, Real.norm_eq_abs, abs_neg] using hC _ hs

def window (K : Set PSL2) (g : PSL2) (t : ℝ) :=
  {x ∈ K | g⁻¹ * x * motion t ∈ K}

theorem window_compact {K : Set PSL2} (hk : IsCompact K) (g : PSL2) (t : ℝ) :
    IsCompact (window K g t) :=
  hk.inter_right (hk.isClosed.preimage
    (show Continuous (fun x => g⁻¹ * x * motion t) by fun_prop))

theorem window_subset (K : Set PSL2) (g : PSL2) (t : ℝ) : window K g t ⊆ K := fun _ h => h.1

theorem overlap_upper {K : Set PSL2} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : PSL2) (t : ℝ),
      modelFrameHaar.real (window K g t) ≤ C * Real.exp (-t) := by
  obtain ⟨B, hB, hb⟩ := compact_dn_bound (hk.inv.mul hk)
  refine ⟨max 1 (B * modelFrameHaar.real (K * (dn '' Icc (-1) 1)⁻¹)), by positivity,
    fun g t => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [mul_right_comm]
  apply slice_upper (window_compact hk g t).measurableSet hk (window_subset K g t) (by positivity)
  intro x
  rcases (slide (window K g t) 1 x).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · rw [he, measure_empty]
    exact bot_le
  have incl : slide (window K g t) 1 x ⊆ Icc (s - B * Real.exp (-t)) (s + B * Real.exp (-t)) := by
    intro r hr
    have e : (g⁻¹ * (x * dn s) * motion t) * dn ((r - s) * Real.exp t) =
        g⁻¹ * (x * dn r) * motion t := by
      rw [mul_assoc, ← dn_motion, ← mul_assoc, mul_assoc _ (x * dn s),
        mul_assoc x, ← dn_add, add_sub_cancel]
    have h := hb ((r - s) * Real.exp t)
      (show dn ((r - s) * Real.exp t) ∈ K⁻¹ * K from
        ⟨_, inv_mem_inv.mpr hs.2.2, _, hr.2.2, by rw [← e]; exact inv_mul_cancel_left _ _⟩)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h
    have hs' := (le_div_iff₀ (Real.exp_pos t)).mpr h
    rw [div_eq_mul_inv, ← Real.exp_neg] at hs'
    obtain ⟨h₁, h₂⟩ := abs_le.mp hs'
    exact ⟨by linarith, by linarith⟩
  apply le_trans (measure_mono incl)
  rw [Real.volume_Icc, show s + B * Real.exp (-t) - (s - B * Real.exp (-t)) =
    2 * (B * Real.exp (-t)) by ring]

end WP.V5.Local.ConformalWitness.Hopf
