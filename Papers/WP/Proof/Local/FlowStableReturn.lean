import Papers.WP.Proof.Local.FlowPivot
import Papers.WP.Proof.Local.FlowDensityRecurrence
import Papers.WP.Proof.Local.FlowProjectionNull

/-! Lifting compact visits and measurable recurrence through the frame quotient. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

local instance stableHaarReturn : Measure.IsHaarMeasure modelFrameHaar :=
  WP.V5.Local.FrameHaar.fixedFrameHaarGeometry.haar

local instance stableRightReturn : Measure.IsMulRightInvariant modelFrameHaar :=
  psl_haar_isMulRightInvariant _

/-- Lift of the visitation statement at discrete times separated by a. -/
def VisitsFrames (Γ : SurfaceGroup) (a : ℝ) : Prop :=
  ∀ᵐ x ∂modelFrameHaar, ∃ K : Set PSL2, IsCompact K ∧
    ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion (n * a) ∈ K

/-- Forward-returning points on the lifted frame space. -/
def returningFrames (Γ : SurfaceGroup) (a : ℝ) : Set PSL2 :=
  {x | ∃ K : Set PSL2, IsCompact K ∧
    ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion (n * a) ∈ K}

/-- Return of projected frames to each fixed measurable subset, read on PSL₂. -/
def FrameRecurs (Γ : SurfaceGroup) (a : ℝ) : Prop :=
  ∀ B : Set (FrameBundle Γ), MeasurableSet B → ∀ᵐ x ∂modelFrameHaar,
    x ∈ returningFrames Γ a → frameProjection Γ x ∈ B →
      ∃ᶠ n : ℕ in atTop, frameProjection Γ (x * motion (n * a)) ∈ B

variable {Γ : SurfaceGroup} {a : ℝ}

theorem VisitsFrames.reverse (h : VisitsFrames Γ a) : VisitsFrames Γ (-a) := by
  have ht := (eventually_mul_right_iff modelFrameHaar turn).mpr h
  filter_upwards [ht] with x hx
  obtain ⟨K, hk, h⟩ := hx
  refine ⟨(fun y => y * turn) '' K, hk.image (continuous_mul_const turn), ?_⟩
  refine h.mono fun n hn => ?_
  obtain ⟨γ, hγ⟩ := hn
  refine ⟨γ, _, hγ, ?_⟩
  simp only [mul_assoc, mul_neg]
  rw [← mul_assoc turn, turn_motion, mul_assoc, turn_mul_turn, mul_one]

private def frameTime (Γ : SurfaceGroup) (a : ℝ) : FrameBundle Γ ≃ᵐ FrameBundle Γ where
  toFun := nativeGeodesicFlow Γ a
  invFun := nativeGeodesicFlow Γ (-a)
  left_inv q := by rw [← native_geodesicFlow_add, add_neg_cancel, native_geodesicFlow_zero]
  right_inv q := by rw [← native_geodesicFlow_add, neg_add_cancel, native_geodesicFlow_zero]
  measurable_toFun := measurable_frameRight Γ _
  measurable_invFun := measurable_frameRight Γ _

private theorem frameTime_iterate (Γ : SurfaceGroup) (a : ℝ) (n : ℕ) (x : PSL2) :
    (frameTime Γ a : FrameBundle Γ → FrameBundle Γ)^[n] (frameProjection Γ x) =
      frameProjection Γ (x * motion (n * a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul,
      motion_add, ← mul_assoc]
    rfl

theorem frameRecurs (Γ : SurfaceGroup) (a : ℝ) : FrameRecurs Γ a := by
  intro B hB
  let E := CompactExhaustion.choice PSL2
  let A (j : ℕ) := frameProjection Γ '' E j
  have ha (j : ℕ) : MeasurableSet (A j) :=
    frame_measurable_image Γ (E.isCompact j).measurableSet
  have hf (j : ℕ) : frameMeasure Γ (A j) ≠ ⊤ :=
    ne_top_of_le_ne_top (E.isCompact j).measure_lt_top.ne
      (frame_measure_image_compact_le Γ (E.isCompact j))
  have ht : MeasurePreserving (frameTime Γ a) (frameMeasure Γ) (frameMeasure Γ) :=
    actual_frameRight_measurePreserving Γ (motion a)
  have hr : ∀ᵐ x ∂modelFrameHaar, ∀ j : ℕ, frameProjection Γ x ∈ B →
      (∃ᶠ n : ℕ in atTop, frameProjection Γ (x * motion (n * a)) ∈ A j) →
      ∃ᶠ n : ℕ in atTop, frameProjection Γ (x * motion (n * a)) ∈ B := by
    apply ae_all_iff.mpr
    intro j
    have hv := (frame_ae_iff Γ).mp (ae_return_of_frequent ht (ha j) (hf j) hB)
    simpa only [frameTime_iterate] using hv
  filter_upwards [hr] with x hx hK hxB
  obtain ⟨K, hk, h⟩ := hK
  obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact hk
  apply hx j hxB
  refine h.mono fun n hn => ?_
  obtain ⟨γ, hγ⟩ := hn
  refine ⟨_, hj hγ, ?_⟩
  rw [mul_assoc]
  exact project_deck Γ γ⁻¹ _

end WP.V5.Local.ConformalWitness.Hopf
