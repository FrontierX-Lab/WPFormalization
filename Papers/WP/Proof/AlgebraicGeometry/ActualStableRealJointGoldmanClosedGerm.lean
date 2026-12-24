import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPlane

/-! The chambers in the normalized chart are constant on either side of the imaginary axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Weighted

variable {Γ : SurfaceGroup} {a : PSLAxis Γ} (S : CutSides a)
    (ha : InjOn (WP.V5.Local.Representation.projection Γ ∘ a.axis) (Ico 0 a.period))


theorem line_inside (t : ℝ) : Weighted.line t ∈ upper := by
  change 0 < (Weighted.line t).im
  rw [line_im]
  exact Real.exp_pos _

theorem chart_axis (t : ℝ) : chartPoint S (a.axis t) = Weighted.line t := by
  rw [chartPoint,S.normalizedAxis,inv_smul_smul]
  apply Complex.ext
  · rw [UpperHalfPlane.coe_re,Axial.axis_re]
    simp [Weighted.line,-Complex.ofReal_exp]
  rw [UpperHalfPlane.coe_im,Axial.axis_im,line_im]

theorem lift_line (t : ℝ) : liftPoint S (Weighted.line t) = a.axis t := by
  rw [← chart_axis S t,lift_chart]

theorem line_shift (i : ℤ) (t : ℝ) :
    coverMove S (a.deck ^ i) (Weighted.line t) = Weighted.line (t + i • a.period) := by
  rw [coverMove,lift_line,Subgroup.coe_zpow,
    WP.V5.Local.ParabolicCut.psl_zpow_smul_axis _ _ _ a.translates,chart_axis,zsmul_eq_mul]

theorem on_axis {z : ℂ} (hz : z ∈ upper) :
    liftPoint S z ∈ axisWall a ↔ z.re = 0 := by
  constructor
  · rintro ⟨t,ht⟩
    have he := congrArg (chartPoint S) ht
    rw [chart_axis,chart_lift S hz] at he
    rw [← he]
    simp [Weighted.line,-Complex.ofReal_exp]
  intro he
  have hx : z = Weighted.line (Real.log z.im) := by
    apply Complex.ext
    · simp [he,Weighted.line,-Complex.ofReal_exp]
    rw [line_im,Real.exp_log hz]
  exact ⟨_,(lift_line S _).symm.trans (congrArg (liftPoint S) hx.symm)⟩

theorem side_local {z : ℂ} (hz : z ∈ upper) (h : liftPoint S z ∈ cutComplement a) :
    ∀ᶠ y in 𝓝 z, side S (liftPoint S y) = side S (liftPoint S z) := by
  filter_upwards [(lift_cont S hz).eventually
    ((region_open _).eventually_mem (in_region S h))] with y hy using side_eq S hy

include ha in
theorem side_germ {z : ℂ} (hz : z ∈ upper) (hr : z.re = 0) :
    ∀ᶠ y in 𝓝 z, side S (liftPoint S y) = if 0 < y.re then S.right else S.left := by
  obtain ⟨U,hU,hx,hu⟩ := actual_simple_cuff_named_side_germ S ha _ ((on_axis S hz).mpr hr)
  filter_upwards [upper_open.mem_nhds hz,
    (lift_cont S hz).eventually (hU.eventually_mem hx)] with y hy hy'
  rcases hu hy' with (h|h)|h
  · have hh : liftPoint S y ∉ cutComplement a := fun h' => h' (mem_iUnion.mpr
      ⟨1,_,h,by simp only [Subgroup.coe_one,one_smul]⟩)
    simp [side,hh,(on_axis S hy).mp h]
  · obtain ⟨u,hu,he⟩ := S.leftSide h
    have he' := congrArg (chartPoint S) he
    rw [chart_lift S hy,chartPoint,inv_smul_smul] at he'
    have hr' : y.re < 0 := he' ▸ (show (u : ℂ).re < 0 from hu)
    rw [side_eq S h,ite_eq_right hr'.not_gt]
  obtain ⟨u,hu,he⟩ := S.rightSide h
  have he' := congrArg (chartPoint S) he
  rw [chart_lift S hy,chartPoint,inv_smul_smul] at he'
  have hr' : 0 < y.re := he' ▸ (show 0 < (u : ℂ).re from hu)
  rw [side_eq S h,ite_eq_left hr']

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
