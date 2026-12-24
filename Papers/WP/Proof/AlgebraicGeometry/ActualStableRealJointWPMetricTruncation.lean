import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneLimitCuff

/-! An invariant height regularizes arbitrary interior Hermitian metrics by a logarithmic cutoff. -/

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


variable {hr} (H : Height hr)
    {L : OpenComplexLineFrames (diagram (comparisons hr))}
    (M : Hermitian.Metric L) (N : Hermitian.Metric (SmoothCurves.line hr L))
local notation "G" => diagram (comparisons hr)
local notation "c₀" => complexify d₀

def logTruncation (j : ℕ) (i : Idx) (z : Model d₀) :=
  (valid hr i).indicator (fun w => Real.smoothTransition (j - H.value i ((c₀).symm w)) *
    (Real.log (N.normSq i w) - Real.log (M.normSq i w))) z

theorem truncation_change (j : ℕ) (a : Arrow (comparisons hr)) {z : Model d₀}
    (hz : z ∈ (G).overlap a) :
    logTruncation H M N j a.i z = logTruncation H M N j a.j (a.branch.change z) := by
  let x := (c₀).symm z
  have he : c₀ x = z := (c₀).apply_symm_apply _
  have hx : x ∈ (charts hr).C.overlap a := by
    change c₀ x ∈ (G).overlap a
    rwa [he]
  have hs := smooth_arrow hr a hx
  change x ∈ smoothOpen hr a.i ↔ (c₀).symm (a.branch.change (c₀ x)) ∈ smoothOpen hr a.j at hs
  rw [he] at hs
  change z ∈ valid hr a.i ↔ a.branch.change z ∈ valid hr a.j at hs
  unfold logTruncation
  by_cases hu : z ∈ valid hr a.i
  · have h := (hs.mp hu)
    have hv := H.invariant a x hx hu
    change H.value a.i x = H.value a.j ((c₀).symm (a.branch.change (c₀ x))) at hv
    rw [he] at hv
    have hm : M.normSq a.i z =
        Complex.normSq (L.changeFrame a z) * M.normSq a.j (a.branch.change z) :=
      M.compatible a z hz
    have hn : N.normSq a.i z =
        Complex.normSq (L.changeFrame a z) * N.normSq a.j (a.branch.change z) :=
      N.compatible a z ⟨hz, hu⟩
    have ht := (Complex.normSq_pos.mpr (L.nonzero a z hz)).ne'
    rw [indicator_of_mem hu, indicator_of_mem h, hm, hn, Real.log_mul ht
      (N.positive a.j _ h).ne', Real.log_mul ht (M.positive a.j _ (valid_sub hr a.j h)).ne',
      add_sub_add_left_eq_sub]
    exact congrArg (fun t => Real.smoothTransition (j - t) * _) hv
  rw [indicator_of_notMem hu, indicator_of_notMem (mt hs.mpr hu)]

theorem truncation_smooth (j : ℕ) (i : Idx) {z : Model d₀} (hz : z ∈ (G).chart i) :
    ContDiffAt ℝ ∞ (logTruncation H M N j i) z := by
  by_cases h : z ∈ valid hr i
  · have hs := (valid_open hr i).mem_nhds h
    have hu := ((H.smooth i).contDiffAt ((smooth_open hr i).mem_nhds h)).comp z
      (c₀).symm.contDiff.contDiffAt
    have hv := ((N.smooth i).contDiffAt hs).log (N.positive i z h).ne'
    have hw := ((M.smooth i).contDiffAt ((G).chartOpen i |>.mem_nhds hz)).log (M.positive i z
      hz).ne'
    refine (((Real.smoothTransition.contDiff.contDiffAt).comp z
      ((contDiffAt_const (c := (j : ℝ))).sub hu)).mul (hv.sub hw)).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy
    rw [logTruncation, indicator_of_mem hy]
    rfl
  have hb : (c₀).symm z ∈ (charts hr).C.chart i := by
    change c₀ ((c₀).symm z) ∈ (G).chart i
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [(c₀).symm.continuous.continuousAt.eventually
    (H.diverges i _ hb h j)] with w hw
  by_cases hy : w ∈ valid hr i
  · rw [logTruncation, indicator_of_mem hy,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hw hy)), zero_mul]
  rw [logTruncation, indicator_of_notMem hy]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
