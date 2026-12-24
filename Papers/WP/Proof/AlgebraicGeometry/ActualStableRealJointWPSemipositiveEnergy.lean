import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveFlux

/-! Local energy of a bounded scalar with semipositive Levi form. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Physical.Liouville ContinuousAlternatingMap
local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)
local notation "Slots" => Fin (2 * WP.dimension g n)


variable {hr}

theorem semipositive_energy (N : Scalar hr 0) (H : Height hr) (i : Idx) {p : V}
    (hp : p ∈ (charts hr).C.chart i) (hpos : ∀ x ∈ smoothOpen hr i, Semipositive N i x)
    (hb : ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖N.value i x‖ ≤ B)
    (he : ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn
      (fun x => ‖fderiv ℝ (H.value i) x‖ ^ 2) (U ∩ smoothOpen hr i)) :
    ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn (fun x => ‖N.metrics.curvature 0 i x‖) (U ∩ smoothOpen hr i) ∧
      IntegrableOn (fun x => ‖(N.metrics.connections.potential 0).form i x‖ ^ 2)
        (U ∩ smoothOpen hr i) := by
  let P := N.metrics.connections.potential 0
  obtain ⟨U, ho, hu, h⟩ := flux_tube (P.gauge H) i hp (N.smooth i) hb he
  let s := U ∩ smoothOpen hr i
  have hs : MeasurableSet s := (ho.inter (smooth_open hr i)).measurableSet
  let b (k : Slots) := burden (N.value i) (unitVector k) (J₀ (unitVector k))
  let T (x : V) := ∑ k : Slots, b k x
  have ht : IntegrableOn T s := integrable_finsetSum _ fun k _ =>
    h _ _ (fun x hx => trace_nonpositive hx (hpos x hx) _)
  have hn (x : V) (hx : x ∈ s) (k : Slots) : 0 ≤ b k x :=
    burden_nonneg (trace_nonpositive hx.2 (hpos x hx.2) _)
  have hm (x : V) (hx : x ∈ s) :=
    semipositive_norm hx.2 (hpos x hx.2) (T := T x) (Finset.sum_nonneg fun k _ => hn x hx k)
      (fun k => Finset.single_le_sum (f := fun k => b k x) (fun j _ => hn x hx j)
        (Finset.mem_univ k))
  have hc : ContinuousOn (N.metrics.curvature 0 i) (smoothOpen hr i) := by
    have hq := ((P.smooth i).fderiv_of_isOpen (smooth_open hr i)
      (show ∞ + 1 ≤ ∞ by simp)).continuousOn
    have hd : ContinuousOn (extDeriv (P.form i)) (smoothOpen hr i) :=
      (alternatizeUncurryFinCLM ℝ V ℝ).continuous.comp_continuousOn hq
    exact hd.congr fun _ hx => (N.metrics.connections.derivative 0 i hx).symm
  refine ⟨U, ho, hu, ?_, ?_⟩
  · refine (ht.const_mul ((2 * d₀ : ℕ) * ((2 * d₀ : ℕ) * (4 * π)⁻¹))).mono'
      ((hc.norm.mono inter_subset_right).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [norm_norm]
    exact (hm x hx).1
  refine (ht.const_mul (((2 * d₀ : ℕ) * (4 * π)⁻¹) ^ 2)).mono'
    ((((P.smooth i).continuousOn.norm.pow 2).mono inter_subset_right).aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hm x hx).2

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
