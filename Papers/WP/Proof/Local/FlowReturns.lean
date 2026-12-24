import Papers.WP.Proof.Local.FlowOverlapLower
import Papers.WP.Proof.Local.FlowMoment

/-! Divergence forces a positive measure of recurrent frames.
The exact displacements are replaced by integer times in a slightly larger compact set. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

attribute [local instance] frameHaar frameRightHaar

theorem relative_window {K : Set PSL2} {x g h : PSL2}
    (hg : x ∈ window K g (radius g)) (hh : x ∈ window K h (radius h)) :
    g⁻¹ * x * motion (radius g) ∈ window K (g⁻¹ * h) (radius h - radius g) := by
  refine ⟨hg.2, ?_⟩
  rw [mul_assoc, mul_assoc _ (motion (radius g)) (motion (radius h - radius g)),
    ← motion_add, add_sub_cancel,
    mul_inv_rev, inv_inv]
  convert hh.2 using 1
  group

theorem frequent_windows (Γ : SurfaceGroup)
    (hd : ¬ Summable (fun γ : Deck Γ => Real.exp (-radius γ))) :
    ∃ K : Set PSL2, IsCompact K ∧
      modelFrameHaar {x | ∃ᶠ g : Deck Γ in cofinite, x ∈ window K g (radius g)} ≠ 0 := by
  obtain ⟨K, hk, c, hc, hl⟩ := overlap_lower
  obtain ⟨B, hb, hu⟩ := overlap_upper hk
  obtain ⟨R, hr, hR⟩ := radius_bound hk
  let A := fun g : Deck Γ => window K g (radius g)
  let μ := modelFrameHaar.restrict K
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hk.measure_lt_top⟩
  have he (g : Deck Γ) : μ.real (A g) = modelFrameHaar.real (A g) :=
    congrArg ENNReal.toReal (Measure.restrict_eq_self _ (window_subset _ _ _))
  refine ⟨K,hk,?_⟩
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (Measure.restrict_le_self (s := K) _)
  apply lt_of_le_of_ne bot_le
  symm
  apply WP.V5.FlowMoment.frequently_mem_measure_ne_zero μ
    (fun g : Deck Γ => Real.exp (-radius g)) (fun g : Deck Γ => radius g)
    A hc (show 0 < max (2 * R) B by positivity) (fun _ => (Real.exp_pos _).le)
    hd (fun _ => radius_nonneg _) (radius_finite Γ) (fun _ => rfl)
    (fun _ => (window_compact hk _ _).measurableSet)
  · intro g
    rw [he]
    exact hl _
  · intro g h hgh hne
    obtain ⟨x,hx,hy⟩ := hne
    constructor
    · have e := abs_le.mp (window_error hR (relative_window hx hy))
      rw [abs_of_nonneg (sub_nonneg.mpr hgh)] at e
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      linarith [le_max_left (2 * R) B, e.2]
    · apply le_trans (measureReal_mono (inter_subset_right (s := A g) (t := A h)))
      rw [he]
      exact (hu _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem positive_returns (Γ : SurfaceGroup)
    (hd : ¬ Summable (fun γ : Deck Γ => Real.exp (-dist UpperHalfPlane.I
      ((γ : PSL2) • UpperHalfPlane.I)))) :
    modelFrameHaar {x | ∃ K : Set PSL2, IsCompact K ∧ ∃ᶠ n : ℕ in atTop,
      ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∈ K} ≠ 0 := by
  obtain ⟨K,hk,h⟩ := frequent_windows Γ hd
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h) (measure_mono ?_))
  intro x hx
  refine ⟨K * (motion '' Icc (-1) 0), hk.mul (isCompact_Icc.image continuous_motion),
    frequently_atTop.mpr fun N => ?_⟩
  have hf : ∀ᶠ g : Deck Γ in cofinite, ¬radius g ≤ (N : ℝ) :=
    (radius_finite Γ N).compl_mem_cofinite
  obtain ⟨g,hg,hN⟩ := (Filter.Frequently.and_eventually hx hf).exists
  refine ⟨⌊radius g⌋₊, Nat.le_floor (le_of_not_ge hN), g, ?_⟩
  have hε : (⌊radius g⌋₊ : ℝ) - radius g ∈ Icc (-1 : ℝ) 0 :=
    ⟨by linarith [Nat.lt_floor_add_one (radius g)], sub_nonpos.mpr
      (Nat.floor_le (radius_nonneg _))⟩
  exact ⟨_, hg.2, _, mem_image_of_mem _ hε, by
    change (g : PSL2)⁻¹ * x * motion (radius g) * motion _ = _
    rw [mul_assoc, ← motion_add, add_sub_cancel]⟩

end WP.V5.Local.ConformalWitness.Hopf
