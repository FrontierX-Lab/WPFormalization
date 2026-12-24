import Papers.WP.Proof.Local.FlowPivot
import Papers.WP.Proof.Local.FlowDensity

/-! Transport of conditional shear densities by the geodesic flow. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

local instance stableHaar : Measure.IsHaarMeasure modelFrameHaar :=
  WP.V5.Local.FrameHaar.fixedFrameHaarGeometry.haar

local instance stableRight : Measure.IsMulRightInvariant modelFrameHaar :=
  psl_haar_isMulRightInvariant _

variable {u : ℝ → PSL2} {F : Set PSL2}

private theorem ae_stable_along (hu : Continuous u) (hF : MeasurableSet F)
    {g : PSL2} (hg : ∀ᵐ x ∂modelFrameHaar, x * g ∈ F ↔ x ∈ F) :
    ∀ᵐ x ∂modelFrameHaar, ∀ᵐ r : ℝ ∂volume, x * u r * g ∈ F ↔ x * u r ∈ F := by
  have h : MeasurableSet {p : PSL2 × ℝ | p.1 * u p.2 * g ∈ F ↔ p.1 * u p.2 ∈ F} := by
    have hm : Measurable (fun p : PSL2 × ℝ => p.1 * u p.2) :=
      measurable_fst.mul (hu.measurable.comp measurable_snd)
    simp only [iff_iff_implies_and_implies, imp_iff_not_or]
    exact ((hF.compl.preimage (hm.mul_const g)).union (hF.preimage hm)).inter
      ((hF.compl.preimage hm).union (hF.preimage (hm.mul_const g)))
  refine (Measure.ae_ae_comm h).mpr (Eventually.of_forall fun r => ?_)
  exact (eventually_mul_right_iff modelFrameHaar (u r)).mpr hg

/-- The time change contracts Lebesgue length and the radius by the same factor. -/
theorem ae_gap_transport (hu : Continuous u) (hF : MeasurableSet F)
    {g : PSL2} (hg : ∀ᵐ x ∂modelFrameHaar, x * g ∈ F ↔ x ∈ F)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ t, u (t * c) * g = g * u t)
    (R : ℝ) : ∀ᵐ x ∂modelFrameHaar, flowGap u F (x * g) R = flowGap u F x (R * c) := by
  have huc : Continuous (fun t => u (t * c)) := hu.comp (continuous_mul_const c)
  filter_upwards [ae_stable_along huc hF hg] with x hx
  have he : {t : ℝ | |t| ≤ R ∧ x * g * u t ∉ F} =ᵐ[volume]
      (· * c) ⁻¹' {s : ℝ | |s| ≤ R * c ∧ x * u s ∉ F} := by
    filter_upwards [hx] with t ht
    apply propext
    rw [mem_preimage]
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos hc, mul_le_mul_iff_left₀ hc]
    rw [mul_assoc, ← hscale t, ← mul_assoc, ht]
  simp only [flowGap, measureReal_def, measure_congr he, Real.volume_preimage_mul_right hc.ne',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hc).le, abs_of_pos (inv_pos.mpr hc)]
  ring

/-- An a.e. flow invariant set has vanishing missing length along backward iterates
    of the conjugated shear, for every fixed positive initial radius. -/
theorem ae_gap_tendsto (hu : Continuous u) (hu' : ∀ s t, u (s + t) = u s * u t)
    (hF : MeasurableSet F) (hg : ∀ t, ∀ᵐ x ∂modelFrameHaar, x * motion t ∈ F ↔ x ∈ F)
    {a : ℝ} (hscale : ∀ (n : ℕ) (t : ℝ),
      u (t * Real.exp (-(n : ℝ))) * motion (n * a) = motion (n * a) * u t)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂modelFrameHaar, x ∈ F →
      Tendsto (fun n : ℕ => flowGap u F (x * motion (n * a)) R) atTop (𝓝 0) := by
  have hs : ∀ᵐ x ∂modelFrameHaar, ∀ n : ℕ,
      flowGap u F (x * motion (n * a)) R = flowGap u F x (R * Real.exp (-(n : ℝ))) :=
    ae_all_iff.mpr fun n => ae_gap_transport hu hF (hg _) (Real.exp_pos _) (hscale n) R
  filter_upwards [hs, ae_flowDense modelFrameHaar hu hu' hF] with x hx hd hxF
  simp_rw [hx]
  refine (hd hxF).comp ?_
  have h : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [mul_zero] using h.const_mul R
  exact mul_pos hR (Real.exp_pos _)

end WP.V5.Local.ConformalWitness.Hopf
