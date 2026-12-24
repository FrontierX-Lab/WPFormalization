import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRegularFrame

/-! Integrable envelopes for the cutoff curvature paired with bounded tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace SmoothCurves.Metrics
variable {hr} (M : Metrics hr) (H : Height hr)

variable {k : ℕ}

theorem local_envelope (i : Idx) {p : V} (h : M.UniformFrames H i p)
    (e : k + 2 = 2 * d₀) {D : ℝ} (hd : 0 ≤ D) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ∀ (j : ℕ) (τ : Alt d₀ k), ‖τ‖ ≤ D →
        ‖TestDensity.value e τ (((M.connections.potential 0).compactForm H j).val.val i x)‖ ≤
          b x := by
  obtain ⟨U, ho, hp, f, hf, hb, he, B, C, hB, hC, h⟩ := h
  let S := U ∩ smoothOpen hr i
  have hS : IsOpen S := ho.inter (smooth_open hr i)
  obtain ⟨N, hN, hn⟩ := TestDensity.bound e (show 0 ≤ D * B ^ k by positivity) hC
  refine ⟨S.indicator (fun x => N * |(fderiv ℝ f x).det|), ?_, ?_, ?_⟩
  · exact (integrable_indicator_iff hS.measurableSet).mpr
      ((Gauge.bounded_det hS hf hb he).const_mul N)
  · exact fun _ => indicator_nonneg (fun _ _ => by positivity) _
  filter_upwards [ho.mem_nhds hp] with x hx hs j τ ht
  have hu : x ∈ S := ⟨hx, hs⟩
  rw [indicator_of_mem hu]
  obtain ⟨A, hA, ha, hΩ⟩ := h x hu
  have hz : 0 < |A.det| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hh
    rw [← hh, zero_mul] at hA
    exact zero_ne_one hA)
  apply (mul_le_mul_iff_right₀ hz).mp
  rw [mul_left_comm _ N, hA, mul_one]
  have ht' : ‖τ.compContinuousLinearMap A‖ ≤ D * B ^ k := by
    refine (τ.norm_compContinuousLinearMap_le A).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity) hd
  have hv := hn _ _ ht' (hΩ j)
  rwa [TestDensity.pullback, norm_mul, Real.norm_eq_abs] at hv

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
