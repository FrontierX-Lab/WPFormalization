import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspScale

/-! The logarithmic quotient of two complete cusp metrics extends across the puncture by zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Liouville

open Metric

variable {a : ℂ} {q t : ℂ → ℂ}

def cuspLog (q : ℂ → ℂ) (z : ℂ) :=
  2 * Real.log ‖deriv q z‖ - Real.log 2 - 2 * Real.log ‖q z‖ - 2 * Real.log (Real.log ‖q z‖)

def cuspModel (a z : ℂ) :=
  -Real.log 2 - 2 * Real.log ‖z - a‖ - 2 * Real.log (Real.log ‖z - a‖)

namespace CuspCoordinate

theorem cusp_limit (h : CuspCoordinate q a) :
    Tendsto (fun z => cuspLog q z - cuspModel a z) (𝓝[≠] a) (𝓝 0) := by
  have hn := norm_ne_zero_iff.mpr h.2.2
  have hd := (h.1.deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).norm.log hn
  have ht := ((hd.sub (h.slope_limit.log hn)).sub (h.log_limit.log one_ne_zero)).const_mul 2
  rw [sub_self, Real.log_one, sub_zero, mul_zero] at ht
  have hq := h.1.continuousAt.tendsto.norm
  rw [h.2.1, norm_zero] at hq
  refine ht.congr' ?_
  filter_upwards [h.ne_zero, (shift_limit a).eventually (eventually_lt_atBot 0),
    self_mem_nhdsWithin, (hq.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds zero_lt_one)] with z hz hs he hm
  have hh := Real.log_neg (norm_pos_iff.mpr hz) hm
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)), Real.log_div hh.ne hs.ne,
    cuspLog, cuspModel]
  ring

theorem difference (h : CuspCoordinate q a) (h' : CuspCoordinate t a) :
    Tendsto (fun z => cuspLog q z - cuspLog t z) (𝓝[≠] a) (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right, sub_zero] using h.cusp_limit.sub h'.cusp_limit
end CuspCoordinate

def CompleteCusp (f : ℂ → ℝ) (a : ℂ) : Prop :=
  f a = 0 ∧ ∃ q, CuspCoordinate q a ∧ f =ᶠ[𝓝[≠] a] cuspLog q

theorem CompleteCusp.continuous_sub {f g : ℂ → ℝ} (hf : CompleteCusp f a)
    (hg : CompleteCusp g a) : ContinuousAt (fun z => f z - g z) a := by
  obtain ⟨h₁, _, hq, hf⟩ := hf
  obtain ⟨h₂, _, ht, hg⟩ := hg
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h₁, h₂, sub_zero]
  exact (hq.difference ht).congr' (hf.sub hg).symm

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
