import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCanonicalHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarBounds

/-! Compact exhaustion for the two-form of an interior potential at zero lengths. -/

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

namespace Potential
variable {hr} (U : Potential hr 0)

def compactForm (H : Height hr) (j : ℕ) : FormTwo hr :=
  regular hr 0 ((U.gauge H).truncate j)

def compactLaw (H : Height hr) (j : ℕ) : CuspLaw hr (U.compactForm H j) := by
  have h := (reference hr 0).add (primitivePotential hr ((U.gauge H).truncate j))
  rw [add_zero] at h
  have h₀ : jump hr 0 = (2 * Real.pi ^ 2) • lineGaugeJump (logarithmicLine hr) := by
    simp [jump]
  rw [h₀] at h
  exact h

theorem compact_class (H : Height hr) (j : ℕ) :
    cuspClass hr (U.compactForm H j) = (2 * Real.pi ^ 2) • logarithmic hr :=
  cusp_comparison hr _ (U.compactLaw H j)

theorem compact_apply (H : Height hr) (j : ℕ) (i : Idx) {x : V}
    (hx : x ∈ smoothOpen hr i) (hb : H.value i x + 1 < j) :
    (U.compactForm H j).val.val i x = extDeriv (U.form i) x := by
  let G := U.gauge H
  have hc := (H.smooth i).continuousOn.continuousAt ((smooth_open hr i).mem_nhds hx)
  have he : (G.truncate j).val i =ᶠ[𝓝 x] G.form i := by
    filter_upwards [G.value_near j i hx, hc.eventually (gt_mem_nhds
      (show H.value i x < (j : ℝ) - 1 by linarith))] with z hz hh
    change H.value i z < (j : ℝ) - 1 at hh
    change G.value j i z = _
    rw [hz, Gauge.weight, Real.smoothTransition.one_of_one_le (by
      change (1 : ℝ) ≤ j - H.value i z
      linarith), one_smul]
  change (smoothSlice hr 0).val.val i x +
    ((charts hr).C.differential 1 (G.truncate j)).val i x = _
  rw [(charts hr).C.differential_apply _ i hx.1, he.extDeriv_eq, ← U.limit_eq H i hx,
    Gauge.limit, indicator_of_mem hx]

theorem compact_agrees (H : Height hr) (i : Idx) {K : Set V}
    (hk : IsCompact K) (hs : K ⊆ smoothOpen hr i) :
    ∀ᶠ j in atTop, ∀ x ∈ K, (U.compactForm H j).val.val i =ᶠ[𝓝 x] extDeriv (U.form i) := by
  obtain ⟨b, hb⟩ := hk.bddAbove_image ((H.smooth i).continuousOn.mono hs)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (b + 1))] with j hj
  intro x hx
  have hc := (H.smooth i).continuousOn.continuousAt ((smooth_open hr i).mem_nhds (hs hx))
  have hle : H.value i x ≤ b := hb (Set.mem_image_of_mem _ hx)
  filter_upwards [(smooth_open hr i).mem_nhds (hs hx), hc.eventually (gt_mem_nhds
    (show H.value i x < (j : ℝ) - 1 by linarith))] with z hz hh
  change H.value i z < (j : ℝ) - 1 at hh
  exact U.compact_apply H j i hz (by linarith)

end Potential
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
