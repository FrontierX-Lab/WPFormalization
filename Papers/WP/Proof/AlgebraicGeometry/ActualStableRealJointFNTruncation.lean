import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGauge

/-! Smooth exact variations recovering the limiting two-form locally on the smooth locus. -/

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

theorem weight_smooth (j : ℕ) (i : Idx) : ContDiffOn ℝ ∞ (G.weight j i) (smoothOpen hr i) :=
  Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub (G.height_smooth i))

theorem value_smooth (j : ℕ) (i : Idx) (x : V) (hx : x ∈ (charts hr).C.chart i) :
    ContDiffAt ℝ ∞ (G.value j i) x := by
  by_cases h : x ∈ smoothOpen hr i
  · exact (((G.weight_smooth j i).smul (G.form_smooth i)).contDiffAt
      ((smooth_open hr i).mem_nhds h)).congr_of_eventuallyEq (G.value_near j i h)
  exact contDiffAt_const.congr_of_eventuallyEq (G.value_boundary j i hx h)

def truncate (j : ℕ) : Primitive hr := by
  refine ⟨G.value j, fun i x hx => (G.value_smooth j i x hx).contDiffWithinAt,?_,?_⟩
  · intro i x hx
    exact indicator_of_notMem (show x ∉ smoothOpen hr i from fun h => hx h.1) _
  intro a x hx
  by_cases hs : x ∈ smoothOpen hr ((charts hr).C.source a)
  · rw [value,indicator_of_mem hs,value,indicator_of_mem ((smooth_arrow hr a hx).mp hs),
      weight,weight,G.height_change a x hx hs,G.form_change a x hx hs]
    rfl
  rw [value,indicator_of_notMem hs,value,indicator_of_notMem (mt (smooth_arrow hr a hx).mpr hs)]
  rfl

theorem agrees (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    ∀ᶠ j : ℕ in atTop, (G.truncate j).val i =ᶠ[𝓝 x] G.form i := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (G.height i x + 1))] with j hj
  have hc := (G.height_smooth i).continuousOn.continuousAt ((smooth_open hr i).mem_nhds hx)
  filter_upwards [G.value_near j i hx,hc.eventually (gt_mem_nhds
    (show G.height i x < (j : ℝ) - 1 by linarith))] with y hy h
  change G.height i y < (j : ℝ) - 1 at h
  change G.value j i y = _
  rw [hy,weight,Real.smoothTransition.one_of_one_le (by linarith),one_smul]

def limit (L : Fin n → ℝ) (i : Idx) (z : V) : Alt d₀ 2 :=
  (smoothOpen hr i).indicator
    (fun y => (smoothSlice hr L).val.val i y + extDeriv (G.form i) y) z

theorem regular_eq (L : Fin n → ℝ) (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    ∀ᶠ j : ℕ in atTop, (regular hr L (G.truncate j)).val.val i x = G.limit L i x := by
  filter_upwards [G.agrees i hx] with j hj
  change (smoothSlice hr L).val.val i x +
    ((charts hr).C.differential 1 (G.truncate j)).val i x = _
  rw [(charts hr).C.differential_apply _ i hx.1,hj.extDeriv_eq,limit,indicator_of_mem hx]

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
