import Papers.WP.Proof.Local.FlowDisplacement

/-! A compact window with an exponential lower bound at every displacement.
No angular distribution hypothesis on the deck orbit is required. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

attribute [local instance] frameHaar frameRightHaar

theorem compact_ends :
    ∃ K : Set PSL2, IsCompact K ∧ ∀ g : PSL2,
      ∃ a ∈ K, ∃ b ∈ K, g = a * motion (radius g) * b := by
  let S : Set PSL2 := {1, turn}
  let A := S * (dn '' Icc (-1) 1)
  let B := (up '' Icc (-1) 1) * S
  have hs : IsCompact S := (Set.toFinite _).isCompact
  have ha : IsCompact A := hs.mul (isCompact_Icc.image continuous_dn)
  have hb : IsCompact B := (isCompact_Icc.image continuous_up).mul hs
  obtain ⟨R, _, hR⟩ := radius_bound (ha.union hb)
  let M := 2 * R + 4
  refine ⟨A * (motion '' Icc (-M) M) ∪ B,
    (ha.mul (isCompact_Icc.image continuous_motion)).union hb, fun g => ?_⟩
  obtain ⟨l, hl, r, hr, s, hs, v, hv, t, ht, hg⟩ := pivot_decomposition g
  have h1 : l * dn s ∈ A := mul_mem_mul hl (mem_image_of_mem _ hs)
  have h2 : up v * r ∈ B := mul_mem_mul (mem_image_of_mem _ hv) hr
  have he := radius_end_error (l * dn s) (up v * r) t
  rw [← hg] at he
  have ht' : t - radius g ∈ Icc (-M) M := by
    obtain ⟨e₁,e₂⟩ := abs_le.mp he
    have h₁ := hR _ (Or.inl h1)
    have h₂ := hR _ (Or.inr h2)
    dsimp [M]
    rcases le_total 0 t with p | p
    · rw [abs_of_nonneg p] at e₁ e₂
      constructor <;> linarith
    · rw [abs_of_nonpos p] at e₁ e₂
      constructor <;> linarith
  refine ⟨_, Or.inl (mul_mem_mul h1 (mem_image_of_mem _ ht')), _, Or.inr h2, ?_⟩
  rw [mul_assoc _ (motion (t - radius g)) (motion (radius g)), ← motion_add, sub_add_cancel]
  exact hg

private theorem upper_slide (r d : ℝ) : |r| ≤ Real.exp (-d) →
    |r * Real.exp d| ≤ 1 := by
  intro h
  rw [abs_mul, abs_of_pos (Real.exp_pos d)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos d).le).trans_eq (by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

theorem overlap_lower :
    ∃ K : Set PSL2, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ ∀ g : PSL2,
      c * Real.exp (-radius g) ≤ modelFrameHaar.real (window K g (radius g)) := by
  obtain ⟨S,hS,h⟩ := compact_ends
  let K := (S ∪ S⁻¹) * brick 1
  have hk : IsCompact K := (hS.union hS.inv).mul (compact_brick 1)
  have hb : 0 < modelFrameHaar.real (brick 1) :=
    ENNReal.toReal_pos brick_pos.ne' (compact_brick 1).measure_lt_top.ne
  refine ⟨K, hk, modelFrameHaar.real (brick 1) / 2, by positivity, fun g => ?_⟩
  obtain ⟨a,ha,b,hb,hg⟩ := h g
  let D := (fun x => a⁻¹ * x) ⁻¹' brick 1
  have hd : MeasurableSet D := (compact_brick 1).measurableSet.preimage
    (show Measurable (fun x => a⁻¹ * x) by fun_prop)
  have he : modelFrameHaar.real D = modelFrameHaar.real (brick 1) := by
    unfold D Measure.real
    rw [measure_preimage_mul]
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (2 : ℝ),
    mul_comm (modelFrameHaar.real D)]
  apply slice_lower (window_compact hk g _).measurableSet
    (window_compact hk g _).measure_lt_top.ne hd (Real.exp_pos _).le (by norm_num)
  intro x hx
  obtain ⟨u,hu,v,hv,s,hs,hx'⟩ :
      ∃ u ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        a⁻¹ * x = up u * motion v * dn s := by
    obtain ⟨_, ⟨_, ⟨u,hu,rfl⟩, _, ⟨v,hv,rfl⟩, rfl⟩, _, ⟨s,hs,rfl⟩, h'⟩ := hx
    exact ⟨u,hu,v,hv,s,hs,h'.symm⟩
  let ε := Real.exp (-radius g)
  have hε : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (radius_nonneg g))
  have hi : Icc (-ε - s) (ε - s) ⊆ slide (window K g (radius g)) 2 x := by
    intro r hr
    have hsr : |s + r| ≤ ε :=
      abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hxr : x * dn r = a * (up u * motion v * dn (s + r)) := by
      rw [dn_add, ← mul_assoc _ (dn s), ← hx', ← mul_assoc, mul_inv_cancel_left]
    refine ⟨⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩, ?_, ?_⟩
    · rw [hxr]
      exact mul_mem_mul (Or.inl ha) (mul_mem_mul
        (mul_mem_mul (mem_image_of_mem _ hu) (mem_image_of_mem _ hv))
        (mem_image_of_mem _ (abs_le.mp (hsr.trans hε))))
    · have e : g⁻¹ = b⁻¹ * (motion (radius g))⁻¹ * a⁻¹ := by
        exact (congrArg Inv.inv hg).trans (by group)
      have he' : motion v * motion (radius g) = motion (radius g) * motion v := by
        rw [← motion_add, ← motion_add, add_comm]
      have hu' : |u * ε| ≤ 1 := by
        rw [abs_mul, abs_of_pos (show 0 < ε from Real.exp_pos _)]
        exact (mul_le_mul (abs_le.mpr hu) hε (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      rw [e, hxr, mul_assoc _ a⁻¹, inv_mul_cancel_left,
        mul_assoc, mul_assoc _ (dn _), dn_motion, ← mul_assoc _ (motion _),
        mul_assoc (up _), he', ← mul_assoc (up _), up_motion, mul_assoc (motion _),
        mul_assoc (motion _), ← mul_assoc, inv_mul_cancel_right]
      exact mul_mem_mul (Or.inr (inv_mem_inv.mpr hb)) (mul_mem_mul
        (mul_mem_mul (mem_image_of_mem _ (abs_le.mp hu')) (mem_image_of_mem _ hv))
        (mem_image_of_mem _ (abs_le.mp (upper_slide _ _ hsr))))
  apply le_trans _ (measure_mono hi)
  rw [Real.volume_Icc, show ε - s - (-ε - s) = 2 * ε by ring]

end WP.V5.Local.ConformalWitness.Hopf
