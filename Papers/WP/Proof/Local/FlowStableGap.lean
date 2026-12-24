import Papers.WP.Proof.Local.FlowStableReturn
import Papers.WP.Proof.Local.FlowStableScale

/-! A nonnegative defect vanishing at infinity vanishes at recurrent points. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

attribute [local instance] stableHaar stableRight

variable {u : ℝ → PSL2} {Γ : SurfaceGroup} {a : ℝ} {S : Set (FrameBundle Γ)}

theorem FrameRecurs.vanish (h : FrameRecurs Γ a)
    {f : FrameBundle Γ → ℝ} (hf : Measurable f) :
    ∀ᵐ x ∂modelFrameHaar, x ∈ returningFrames Γ a →
      Tendsto (fun n : ℕ => f (frameProjection Γ (x * motion (n * a)))) atTop (𝓝 0) →
        f (frameProjection Γ x) ≤ 0 := by
  have hs : ∀ᵐ x ∂modelFrameHaar, ∀ i : ℕ, x ∈ returningFrames Γ a →
      1 / ((i : ℝ) + 1) < f (frameProjection Γ x) →
        ∃ᶠ n : ℕ in atTop, 1 / ((i : ℝ) + 1) <
          f (frameProjection Γ (x * motion (n * a))) :=
    ae_all_iff.mpr fun _ => h _ (measurableSet_lt measurable_const hf)
  filter_upwards [hs] with x hx hret hlim
  by_contra! hpos
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hpos
  obtain ⟨n, hlt, hgt⟩ := ((hx i hret hi).and_eventually
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity)))).exists
  exact (not_lt_of_ge hlt.le) hgt

theorem FrameRecurs.gap_zero (h : FrameRecurs Γ a)
    (hu : Continuous u) (hu' : ∀ s t, u (s + t) = u s * u t)
    (hscale : ∀ (n : ℕ) (t : ℝ),
      u (t * Real.exp (-(n : ℝ))) * motion (n * a) = motion (n * a) * u t)
    (hS : MeasurableSet S) (hg : ∀ t, ∀ᵐ x ∂modelFrameHaar,
      frameProjection Γ (x * motion t) ∈ S ↔ frameProjection Γ x ∈ S)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂modelFrameHaar, x ∈ returningFrames Γ a → frameProjection Γ x ∈ S →
      flowGap u (frameProjection Γ ⁻¹' S) x R = 0 := by
  let f (q : FrameBundle Γ) := volume.real
    {t : ℝ | |t| ≤ R ∧ frameRight Γ (u t) q ∉ S} / R
  have hf : Measurable f := by
    let := frameBundle_t2 Γ
    let := frameBundle_secondCountable Γ
    apply (Measurable.measurable_comp_iff_of_surjective
      (continuous_frameProjection Γ).measurable (frame_quotient Γ).surjective).mp
    exact measurable_flowGap hu (hS.preimage (continuous_frameProjection Γ).measurable) R
  have ht := ae_gap_tendsto hu hu' (hS.preimage (continuous_frameProjection Γ).measurable)
    hg hscale hR
  filter_upwards [h.vanish hf, ht] with x hx hc hret hmem
  exact le_antisymm (hx hret (hc hmem)) (div_nonneg measureReal_nonneg hR.le)

theorem FrameRecurs.ae_mem (h : FrameRecurs Γ a)
    (hu : Continuous u) (hu' : ∀ s t, u (s + t) = u s * u t)
    (hscale : ∀ (n : ℕ) (t : ℝ),
      u (t * Real.exp (-(n : ℝ))) * motion (n * a) = motion (n * a) * u t)
    (hS : MeasurableSet S) (hg : ∀ t, ∀ᵐ x ∂modelFrameHaar,
      frameProjection Γ (x * motion t) ∈ S ↔ frameProjection Γ x ∈ S) :
    ∀ᵐ x ∂modelFrameHaar, x ∈ returningFrames Γ a → frameProjection Γ x ∈ S →
      ∀ᵐ r : ℝ ∂volume, frameProjection Γ (x * u r) ∈ S := by
  have hv : ∀ᵐ x ∂modelFrameHaar, ∀ n : ℕ, x ∈ returningFrames Γ a →
      frameProjection Γ x ∈ S →
      flowGap u (frameProjection Γ ⁻¹' S) x (n + 1) = 0 :=
    ae_all_iff.mpr fun n => h.gap_zero hu hu' hscale hS hg (by positivity)
  filter_upwards [hv] with x hx hret hxS
  have ht (n : ℕ) : ∀ᵐ r : ℝ ∂volume, |r| ≤ n + 1 → frameProjection Γ (x * u r) ∈ S := by
    have hz := (div_eq_zero_iff.mp (hx n hret hxS)).resolve_right
      (show (n : ℝ) + 1 ≠ 0 by positivity)
    have hfin : volume {r : ℝ | |r| ≤ n + 1 ∧ frameProjection Γ (x * u r) ∉ S} ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (show volume (Metric.closedBall (0 : ℝ) (n + 1)) < ⊤ from measure_closedBall_lt_top).ne
        (measure_mono ?_)
      exact fun r hr => by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr.1
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff hfin).mp hz)]
      with r hr hr'
    exact of_not_not fun hn => hr ⟨hr', hn⟩
  filter_upwards [ae_all_iff.mpr ht] with r hr
  obtain ⟨n, hn⟩ := exists_nat_gt |r|
  exact hr n (by linarith)

end WP.V5.Local.ConformalWitness.Hopf
