import Papers.WP.Proof.Local.FlowStableAction

/-! The measurable set of forward returns and its strict symmetries. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

attribute [local instance] stableHaar stableRight

variable {Γ : SurfaceGroup} {x : PSL2}

/-- The recurrent frame event on the quotient, using a countable compact exhaustion. -/
def visitLocus (Γ : SurfaceGroup) : Set (FrameBundle Γ) :=
  ⋃ j : ℕ, {q | ∃ᶠ n : ℕ in atTop,
    frameRight Γ (motion n) q ∈ frameProjection Γ '' CompactExhaustion.choice PSL2 j}

theorem measurableSet_visitLocus (Γ : SurfaceGroup) : MeasurableSet (visitLocus Γ) := by
  refine MeasurableSet.iUnion fun j => ?_
  simp only [frequently_atTop, ← bex_def, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun k => MeasurableSet.biUnion (to_countable _) fun n _ =>
    (frame_measurable_image Γ ((CompactExhaustion.choice PSL2).isCompact j).measurableSet).preimage
      (measurable_frameRight Γ (motion n))

theorem mem_visitLocus_iff (Γ : SurfaceGroup) (x : PSL2) :
    frameProjection Γ x ∈ visitLocus Γ ↔ x ∈ returningFrames Γ 1 := by
  let E := CompactExhaustion.choice PSL2
  rw [visitLocus, mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨E j, E.isCompact j, ?_⟩
    refine hj.mono fun n hn => ?_
    obtain ⟨y, hy, he⟩ := hn
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (show x * motion n ∈ MulAction.orbit (Deck Γ) y from Quotient.exact he.symm)
    change (γ : PSL2) * y = x * motion n at hγ
    refine ⟨γ, ?_⟩
    rwa [mul_one, mul_assoc, ← hγ, inv_mul_cancel_left]
  rintro ⟨K, hK, h⟩
  obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hK
  refine ⟨j, h.mono fun n hn => ?_⟩
  obtain ⟨γ, hγ⟩ := hn
  refine ⟨_, hj hγ, ?_⟩
  rw [mul_one, mul_assoc]
  exact project_deck Γ γ⁻¹ _

theorem returningFrames_motion (hx : x ∈ returningFrames Γ 1) (t : ℝ) :
    x * motion t ∈ returningFrames Γ 1 := by
  obtain ⟨K, hK, h⟩ := hx
  refine ⟨(fun y => y * motion t) '' K, hK.image (continuous_mul_const _), ?_⟩
  refine h.mono fun n hn => ?_
  obtain ⟨γ, hγ⟩ := hn
  refine ⟨γ, _, hγ, ?_⟩
  simp only [mul_assoc, ← motion_add, add_comm t]

open scoped Pointwise in
theorem returningFrames_up (hx : x ∈ returningFrames Γ 1) (t : ℝ) :
    x * up t ∈ returningFrames Γ 1 := by
    obtain ⟨K, hK, h⟩ := hx
    refine ⟨K * (up '' Icc (-|t|) |t|), hK.mul (isCompact_Icc.image continuous_up), ?_⟩
    refine h.mono fun n hn => ?_
    obtain ⟨γ, hγ⟩ := hn
    have he : t * Real.exp (-((n : ℝ) * 1)) ∈ Icc (-|t|) |t| := by
      apply abs_le.mp
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by simp))
    refine ⟨γ, _, hγ, _, mem_image_of_mem up he, ?_⟩
    simp only [mul_assoc, up_motion]

theorem motion_preserves_visitLocus (Γ : SurfaceGroup) (t : ℝ) :
    FrameFixed Γ (visitLocus Γ) (motion t) := by
  refine Eventually.of_forall fun x => ?_
  rw [mem_visitLocus_iff, mem_visitLocus_iff]
  refine ⟨fun h => ?_, fun h => returningFrames_motion h t⟩
  simpa only [mul_assoc, ← motion_add, add_neg_cancel, motion_zero, mul_one]
    using returningFrames_motion h (-t)

theorem up_preserves_visitLocus (Γ : SurfaceGroup) (t : ℝ) :
    FrameFixed Γ (visitLocus Γ) (up t) := by
  refine Eventually.of_forall fun x => ?_
  rw [mem_visitLocus_iff, mem_visitLocus_iff]
  refine ⟨fun h => ?_, fun h => returningFrames_up h t⟩
  simpa only [mul_assoc, ← up_add, add_neg_cancel, up_zero, mul_one]
    using returningFrames_up h (-t)

end WP.V5.Local.ConformalWitness.Hopf
