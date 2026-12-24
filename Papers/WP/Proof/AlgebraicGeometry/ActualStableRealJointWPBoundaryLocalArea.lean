import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryMajorant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundedTop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAreaChart

/-! The bounded Monge–Ampère mass gives an integrable majorant at each boundary point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀
local notation "Ψ" => (N.metrics.connections.potential 0)

theorem reference_estimate {p : V} (h : p ∈ (charts hr).C.chart i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, ‖(reference hr 0).localForm i x‖ ≤ B ∧
      ‖(smoothSlice hr 0).val.val i x‖ ≤ B := by
  let a := (reference hr 0).localForm i
  let b := (smoothSlice hr 0).val.val i
  have ha : ContinuousAt a p := ((reference hr 0).smooth i).continuousOn.continuousAt
    (((charts hr).C.chartOpen i).mem_nhds h)
  have hb : ContinuousAt b p := ((charts hr).C.smoothAt (smoothSlice hr 0).val i h).continuousAt
  refine ⟨‖a p‖ + ‖b p‖ + 1, by positivity, ?_⟩
  filter_upwards [ha.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hb.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx hy
  exact ⟨hx.le.trans (by linarith only [norm_nonneg (b p)]),
    hy.le.trans (by linarith only [norm_nonneg (a p)])⟩

theorem local_area {p : V} (h : p ∈ (charts hr).C.chart i)
    (hp : ∀ x ∈ smoothOpen hr i, Semipositive N i x) (H : Height hr)
    {s : V → ℝ} {K D : ℝ}
    (hd : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖N.value i x‖ ≤ D)
    (hs : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ‖s x‖ ≤ K ∧ ContDiffAt ℝ ∞ s x ∧ ∀ u,
        dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤
          -(dir u (H.value i) x) ^ 2 - ‖u‖ ^ 2) :
    (N.metrics.gauge 0 H).AreaBound 0 i p := by
  obtain ⟨B,hB,hb⟩ := reference_estimate h
  obtain ⟨C,_,hc⟩ := Gauge.transition_bound
  let M := gaugeBound B C
  let f := combined D M (N.value i) s
  have hm : 0 ≤ M := by unfold M gaugeBound; positivity
  have hf : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ‖f x‖ ≤ ‖4 * π * M‖ * ((2 * D + 1) ^ 2 / 2 + K) ∧ ContDiffAt ℝ ∞ f x ∧
      ∀ u, dir u (dir u f) x + dir (J u) (dir (J u) f) x ≤ 0 := by
    filter_upwards [hs,hd] with x hx hx' hu
    obtain ⟨h₁,h₂,h₃⟩ := hx hu
    exact ⟨combined_bound (hx' hu) h₁, combined_smooth (N.smooth i x hu) h₂ D M,
      fun u => (combined_dominates hu (hp x hu) H hm (hx' hu) h₂ h₃ u).1⟩
  obtain ⟨U,ho,hu,hi⟩ := bounded_top hr i p h f hf
  obtain ⟨T,ht,ht',htp⟩ := mem_nhds_iff.mp (hb.and (hs.and hd))
  refine ⟨_,U ∩ T,ho.inter ht',⟨hu,htp⟩,(hi.mono_set
    (show U ∩ T ∩ smoothOpen hr i ⊆ U ∩ smoothOpen hr i from fun _ hx =>
      ⟨hx.1.1,hx.2⟩)).const_mul (densityConstant d₀),?_⟩
  intro y hy j
  obtain ⟨⟨ho₁,ho₂⟩,hs',hd'⟩ := ht hy.1.2
  obtain ⟨_,h₂,h₃⟩ := hs' hy.2
  exact truncated_density hy.2 (hp y hy.2) H j hB ho₁ ho₂ hc (hd' hy.2) h₂ h₃


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
