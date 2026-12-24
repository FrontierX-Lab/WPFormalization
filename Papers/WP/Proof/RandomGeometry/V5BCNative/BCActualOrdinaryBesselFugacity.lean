import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryCriticalFugacitySlope
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringFugacity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.SourceSeriesDictionary

/-! The subcritical Bessel coordinate gives the actual angular half-type
partition and approaches the original normalized black fugacity from below. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP WP.Analysis VertexRoot CoefficientRoot CriticalNormalization

theorem leafFugacityAt_subcritical {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    leafFugacityAt y ∈ Ioo 0 xiCrit := by
  have hf := XR_strictMonoOn
  refine ⟨div_pos ?_ (sq_pos_of_pos Real.pi_pos), ?_⟩
  · have h := hf (mem_Iic.mpr y₀_pos.le) (mem_Iic.mpr hy.2.le) hy.1
    rwa [XR_zero] at h
  · rw [← leafFugacityAt_critical, leafFugacityAt, leafFugacityAt]
    exact div_lt_div_of_pos_right (hf (mem_Iic.mpr hy.2.le) (mem_Iic.mpr le_rfl) hy.2)
      (sq_pos_of_pos Real.pi_pos)

private theorem scaledRealInverse_leafFugacityAt {y : ℝ} (hy : y ≤ y₀) :
    scaledRealInverse (leafFugacityAt y) = y / Real.pi^2 := by
  unfold scaledRealInverse leafFugacityAt
  rw [show Real.pi ^ 2 * (XR y / Real.pi^2) = XR y by field_simp,
    inverseY_eq_of_root _ _ hy rfl]

private theorem halfPartitionAt_hasDerivAt (y : ℝ) :
    HasDerivAt halfPartitionAt (a (y / 4) / Real.pi ^ 2) y := by
  let z := y / Real.pi^2
  have hd := (markedEntire_hasDerivAt (Real.pi / 2) (z : ℂ)).real_of_complex
  have harg : (↑(Real.pi / 2) : ℂ)^2 * (z : ℂ) = ((y / 4 : ℝ) : ℂ) := by
    have hr : (Real.pi / 2)^2 * z = y / 4 := by
      dsimp [z]
      field_simp [Real.pi_ne_zero]
      ring
    exact_mod_cast hr
  rw [harg, derivX_ofReal, Complex.ofReal_re] at hd
  have hf : HasDerivAt (markedReal (Real.pi / 2)) (a (y / 4)) z := hd
  have hg := (hasDerivAt_id y).div_const (Real.pi ^ 2)
  have h := hf.comp y hg
  convert h using 1
  · rfl
  · ring

private theorem halfPartitionAt_strictMonoOn : StrictMonoOn halfPartitionAt (Icc 0 y₀) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 y₀)
    (fun y _ => (halfPartitionAt_hasDerivAt y).continuousAt.continuousWithinAt)
  intro y hy
  rw [(halfPartitionAt_hasDerivAt y).deriv]
  have hy' : y ∈ Ioo 0 y₀ := by simpa only [interior_Icc] using hy
  exact div_pos (a_pos_before_y₀ _ (by linarith [hy'.2, y₀_pos])) (sq_pos_of_pos Real.pi_pos)

theorem halfPartitionAt_subcritical {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    halfPartitionAt y ∈ Ioo 0 ordinaryQ := by
  have h0 : halfPartitionAt 0 = 0 := by
    unfold halfPartitionAt markedReal markedEntire
    simp
  constructor
  · rw [← h0]
    exact halfPartitionAt_strictMonoOn ⟨le_rfl, y₀_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  · rw [← halfPartitionAt_critical]
    exact halfPartitionAt_strictMonoOn ⟨hy.1.le, hy.2.le⟩ ⟨y₀_pos.le, le_rfl⟩ hy.2

/-- The subcritical scalar along the positive Bessel inverse branch is
the literal partition of the original angular half-type trees. -/
theorem ordinaryHalfPartition_leafFugacityAt {y : ℝ} (hy : y ∈ Ioo 0 y₀) :
    ordinaryHalfPartition (ENNReal.ofReal (leafFugacityAt y)) =
      ENNReal.ofReal (halfPartitionAt y) := by
  have hx := leafFugacityAt_subcritical hy
  have hθ : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
  have hX : leafFugacityAt y ∈ Ico 0 xiCrit := ⟨hx.1.le, hx.2⟩
  have h := actual_cell_real_eq_on_subcritical _ hθ hX
  change (actualCellGerm (Real.pi / 2) ((leafFugacityAt y : ℝ) : ℂ)).re =
    markedReal (Real.pi / 2) (scaledRealInverse (leafFugacityAt y)) at h
  rw [ordinaryHalfPartition_eq_treeSeries, actual_treeSeries_subcritical _ hθ _ hX, h,
    scaledRealInverse_leafFugacityAt hy.2.le]
  rfl

/-- The normalized actual black fugacity approaches one from below. -/
theorem normalizedHalfPartitionAt_tendsto_left :
    Tendsto (fun y : ℝ => halfPartitionAt y / ordinaryQ) (𝓝[<] y₀) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := ((halfPartitionAt_hasDerivAt y₀).continuousAt.div_const ordinaryQ).tendsto
    rw [halfPartitionAt_critical, div_self NativeQ.ordinaryQ_pos.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [(eventually_gt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy₁ hy₂
    exact (div_lt_one NativeQ.ordinaryQ_pos).mpr (halfPartitionAt_subcritical ⟨hy₁, hy₂⟩).2

end WP.V5.Brownian.BC.OrdinaryOffspring
