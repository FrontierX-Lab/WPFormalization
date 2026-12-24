import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityIntegral

/-! Transfer the finite chart projection back from its regular locus. -/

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

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


open Pieces

namespace Identification

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Idx" => Index (families hr)
local notation "X₀" => BorderedWP.MarkedClass P L

variable {m : ℕ} (W : (domains hr).FiniteCover m)
local notation "k" i:max => Cutoff.target (FiniteCover.piece W i)
local notation "ξ" => (fun i : Fin m => α (k i))

attribute [local instance] measurableAlt borelAlt

open Surgery

theorem chart_integral (N : SmoothCurves.Metrics hr) (H : Height hr)
    (h : J.RegularLoci hr F (N.curvature L)) (ha : J.GoodFibres hr F (N.curvature L))
    {f : BorderedWP.Moduli P L → ℝ} (hf : Integrable f ν) :
    let q := fun i z => f (J.point hr F O (k i) z) *
      ((W.normalized (comparisons hr) i).realWeight z * liouville (N.curvature L (k i) z))
    (∀ i, Integrable (q i)) ∧ (∫ x, f x ∂ν) = ∑ i, ∫ z, q i z := by
  intro q
  let U := N.gauge L H
  have hs : J.RegularLoci hr F (U.limit L) := by
    intro i y hy hn
    rw [N.limit_eq L H i hy] at hn
    obtain ⟨u, hc, hu, hg⟩ := h i y hy hn
    refine ⟨u, hc, hu, fun b => ?_⟩
    filter_upwards [hg b, (smooth_open hr i).mem_nhds hy] with z hz hs
    rw [N.limit_eq L H i hs]
    exact hz
  have ht : J.GoodFibres hr F (U.limit L) := by
    intro i
    filter_upwards [ha i] with z hz x hx y hy hd he
    rw [N.limit_eq L H i hy]
    exact hz x hx y hy hd he
  let β := derivativeDensity (fun i => U.limit L (k i))
  have hβ (i : Fin m) : Measurable (β i) :=
    (liouville_continuous _).measurable.comp (U.limit_measurable L _)
  have hπ := J.regular_measurable hr F O (U.limit L) W hs
  have hr' := J.regular_registration hr F O (U.limit L) W hs ht
  refine integrate_projected_density hf hπ (weighted_measurable _ _ hβ)
    (registered_nonneg hr F O W hr') (measured hr F O W hπ hβ hr') q ?_
  intro i
  filter_upwards [smooth_full hr (W.piece i)] with z hz
  let w := W.normalized (comparisons hr) i
  change w.realWeight z * liouville (U.limit L (k i) z) *
      f (J.regularPoint hr F O (U.limit L) (k i) z) =
    f (J.point hr F O (k i) z) * (w.realWeight z * liouville (N.curvature L (k i) z))
  by_cases hw : w.realWeight z = 0
  · rw [hw,zero_mul,zero_mul,zero_mul,mul_zero]
  have hv : z ∈ smoothOpen hr (k i) := (hz (w.supportReal hw)).2
  have heq : U.limit L (k i) z = N.curvature L (k i) z := N.limit_eq L H _ hv
  by_cases hn : liouville (U.limit L (k i) z) = 0
  · rw [← heq,hn,mul_zero,zero_mul,mul_zero]
  rw [J.regularPoint_eq hr F O (U.limit L) ⟨hv,hn⟩,J.point_eq hr F O hv,← heq]
  exact mul_comm _ _

end Identification

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
