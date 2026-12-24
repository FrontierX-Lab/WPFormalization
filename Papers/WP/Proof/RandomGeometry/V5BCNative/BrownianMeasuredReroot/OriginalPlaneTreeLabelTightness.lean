import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePathLimit

/-! Tightness of the actual interpolated head of the uniform labelled plane tree. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring OddBridge

private theorem odd_mesh_level (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ 2 * 169 / L ^ 4 ≤ δ := by
  let L := 2 * 169 / δ + 1
  have h₁ : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL := zero_lt_one.trans_le h₁
  refine ⟨L, hL, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h₂ : 2 * 169 ≤ δ * L := by
    unfold L
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith
  exact h₂.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide)) hδ.le)

theorem tight_plane_label_path :
    IsTightMeasureSet (range (fun n =>
      (planeLabelPathLaw (Mark.scale (n + 1)) n : Measure C(I, ℝ)))) := by
  let _ (m : ℕ) : MeasurableSpace (OddBridge m) := ⊤
  let _ (m : ℕ) : MeasurableSingletonClass (OddBridge m) := ⟨fun _ => trivial⟩
  let μ (n : ℕ) : ProbabilityMeasure (Marked (n + 1)) :=
    ⟨(uniformMarked (n + 1)).toMeasure, inferInstance⟩
  let F (n : ℕ) := Mark.sample (Nat.succ_pos n)
  have hF (n : ℕ) : Measurable (F n) := measurable_of_countable _
  have he (n : ℕ) : (planeLabelPathLaw (Mark.scale (n + 1)) n : Measure C(I, ℝ)) =
      ((μ n).map (F n) : Measure C(I, ℝ)) := by
    rw [← Mark.sample_law, ProbabilityMeasure.toMeasure_map]
    exact (PMF.toMeasure_map _ _ (hF n)).symm
  simp_rw [he]
  apply continuousSpatial_path_tight_map_of_eventual_good_event μ F hF
  · exact fun n => Eventually.of_forall (Mark.sample_zero (Nat.succ_pos n))
  intro δ hδ
  obtain ⟨L, hL, hδL⟩ := odd_mesh_level δ hδ
  refine ⟨Mark.tailCost L, Mark.tailCost_nonneg L, Eventually.of_forall fun n => ?_⟩
  refine ⟨Mark.good (n + 1) L, ?_, ?_⟩
  · exact (Mark.bad_walk_bound L hL).trans (ENNReal.ofReal_le_ofReal hδL)
  intro k i v hv
  apply Mark.tail_on_good
  intro w hw
  exact Mark.conditional_tail (Nat.succ_pos n) L hL w hw k i v hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
