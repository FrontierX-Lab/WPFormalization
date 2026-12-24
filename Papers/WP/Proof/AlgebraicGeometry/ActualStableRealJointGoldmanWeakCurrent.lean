import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWeakTrace

/-! Compact currents from bounded semipositive metrics on a complex curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}


open SmoothCurves Boundary ContinuousAlternatingMap
open scoped Real

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)
local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))
local notation "Slots" => Fin (2 * WP.dimension g n)

variable {N : Scalar hr 0} {i : Index (families hr)}

theorem weak_scalar_energy (hd : d₀ = 1) (N : Scalar hr 0) (H : Height hr) (i : Idx) {p : V}
    (hp : p ∈ (charts hr).C.chart i)
    (hpos : ∀ x ∈ smoothOpen hr i, 0 ≤ leviCoefficient (N.value i) x)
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
    h _ _ (fun x hx => weak_trace_sign hd hx (hpos x hx) _)
  have hn (x : V) (hx : x ∈ s) (k : Slots) : 0 ≤ b k x :=
    burden_nonneg (weak_trace_sign hd hx.2 (hpos x hx.2) _)
  have hm (x : V) (hx : x ∈ s) :=
    weak_energy_norm hd hx.2 (hpos x hx.2) (T := T x) (Finset.sum_nonneg fun k _ => hn x hx k)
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


theorem weak_bounded_current (hd : d₀ = 1) (N : Scalar hr 0)
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, 0 ≤ leviCoefficient (N.value i) y)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖N.value i x‖ ≤ B) :
    RepresentsCurrent hr ((2 * Real.pi ^ 2) • StableReal.Joint.logarithmic hr)
      (fun i => extDeriv ((N.metrics.connections.potential 0).form i)) := by
  apply N.metrics.represents_of_energy
  intro i p hy H he
  apply weak_scalar_energy hd N H i hy (hp i) _ he
  by_cases hs : p ∈ smoothOpen hr i
  · have hc := (N.smooth i p hs).continuousAt
    refine ⟨‖N.value i p‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx _
    exact hx.le
  exact hb i p hy hs


end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
