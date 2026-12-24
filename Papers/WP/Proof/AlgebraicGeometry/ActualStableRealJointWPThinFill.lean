import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRemovable

/-! The annulus maximum principle with the marked centre filled in. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

theorem fill_frame {F : ℂ → ℝ} {s : Set ℂ} (hf : ∀ z ∈ s, removable F z) :
    ∃ G : ℂ → ℝ, (∀ z, z ≠ 0 → G z = F z) ∧ ∀ z ∈ s, LogFrame G z := by
  have hr : ∀ {G : ℂ → ℝ}, (∀ z, z ≠ 0 → G z = F z) →
      ∀ z ∈ s, z ≠ 0 → LogFrame G z := by
    intro G he z hz hn
    obtain ⟨H,hH,he'⟩ := hf z hz
    apply hH.congr
    filter_upwards [eventually_ne_nhds hn,he'] with w hw hw'
    exact (he w hw).trans (hw' hw)
  by_cases h : (0 : ℂ) ∈ s
  · obtain ⟨H,hH,he⟩ := hf 0 h
    let G := fun z => if z = 0 then H z else F z
    have hG : ∀ z, z ≠ 0 → G z = F z := fun z hz => ite_eq_right hz
    refine ⟨G,hG,fun z hz => ?_⟩
    by_cases hn : z = 0
    · subst z
      apply hH.congr
      filter_upwards [he] with w hw
      unfold G
      split
      · rfl
      · exact hw (by assumption)
    exact hr hG z hz hn
  exact ⟨F,fun _ _ => rfl,fun z hz =>
    hr (G := F) (fun _ _ => rfl) z hz (fun he => h (he ▸ hz))⟩

theorem removable_bound {F : ℂ → ℝ} {s : Set ℂ} {B : ℝ}
    (hs : IsCompact s) (hf : ∀ z ∈ s, removable F z)
    (hb : ∀ z ∈ s, s ∉ 𝓝 z → z ≠ 0 ∧ F z ≤ B) :
    ∀ z ∈ s, z ≠ 0 → F z ≤ B := by
  obtain ⟨G,he,hG⟩ := fill_frame hf
  have hc : ContinuousOn G s := by
    intro z hz
    obtain ⟨v,hv,h⟩ := hG z hz
    exact ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      hv.continuousAt)).congr (h.mono fun _ hw => hw.symm)).continuousWithinAt
  intro z hz hn
  rw [← he z hn]
  refine peak_bound hs hc (fun w hw h => ⟨?_,hG w hw⟩) z hz
  by_contra hs'
  obtain ⟨hw',hle⟩ := hb w hw hs'
  exact (not_lt.mpr ((he w hw').trans_le hle)) h

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
