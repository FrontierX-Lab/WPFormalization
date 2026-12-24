import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTruncation

/-! Measurable limiting forms and integrability of their physical densities. -/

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

namespace Gauge

variable {hr} (G : Gauge hr)

open ContinuousAlternatingMap

attribute [local instance] measurableAlt borelAlt

theorem limit_measurable (L : Fin n → ℝ) (i : Idx) : Measurable (G.limit L i) := by
  apply measurable_of_restrict_of_restrict_compl (smooth_open hr i).measurableSet
  · apply Continuous.measurable
    rw [← continuousOn_iff_continuous_domRestrict]
    intro x hx
    have hc := ((charts hr).C.smoothAt (smoothSlice hr L).val i hx.1).continuousAt
    have hd := ((G.form_smooth i).contDiffAt
      ((smooth_open hr i).mem_nhds hx)).continuousAt_fderiv (by simp)
    have he : ContinuousAt (extDeriv (G.form i)) x :=
      (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
        hd
    apply (hc.add he).continuousWithinAt.congr
    · exact fun _ hz => indicator_of_mem hz _
    exact indicator_of_mem hx _
  · apply measurable_const'
    intro x y
    change G.limit L i x.val = G.limit L i y.val
    rw [limit,indicator_of_notMem x.property,limit,indicator_of_notMem y.property]

variable {m : ℕ} (W : (domains hr).FiniteCover m)

def profile (L : Fin n → ℝ) (i : Fin m) := G.limit L (W.piece i).target

theorem profile_measurable (L : Fin n → ℝ) (i : Fin m) :
    Measurable (derivativeDensity (G.profile W L) i) :=
  (liouville_continuous _).measurable.comp (G.limit_measurable L _)

theorem profile_tendsto (L : Fin n → ℝ) (i : Fin m) :
    ∀ᵐ z : V, (W.piece i).realWeight z ≠ 0 →
      Tendsto (fun j => (regular hr L (G.truncate j)).val.val (W.piece i).target z)
        atTop (𝓝 (G.profile W L i z)) := by
  filter_upwards [smooth_full hr (W.piece i)] with z hz hw
  apply tendsto_const_nhds.congr'
  filter_upwards [G.regular_eq L _ (hz ((W.piece i).supportReal hw)).2] with j hj
  exact hj.symm

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
