import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuietPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowLift

/-! A regular equivariant family with the chosen disk center. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)


theorem controlled_flow (x : V) (hx : x ∈ smoothOpen h i) :
    let _ := hx.2
    ∃ flow : MarkedFlow h i x, MarkedFlow.Control h i flow := by
  let _ := hx.2
  obtain ⟨E,r,F,L,b,r₀,S,G,he,ho,hb,hg,hq,hu⟩ := based_family h i x hx
  let H := centredDisk b F L
  let H' := H ∘ (c₀).symm
  have hl : PlaneLift G (plane h (Y₀ x) E F b.toSL2R) H' := by
    apply plane_lift h i hx E F b L (fun y => diskCenter F (L y) b)
      (fun _ => diskCenter_apply _ _ _) G
    filter_upwards [hu] with y hy
    obtain ⟨hs,J,_,h₁,h₂⟩ := hy.2
    exact ⟨hs,J,h₁,h₂⟩
  have hz : diskLift b.toSL2R 0 = b := by
    have hI : cayley UpperHalfPlane.I = 0 := by simp [cayley]
    rw [diskLift,←hI,disk_source,b.toSL2R_smul_I]
  have hq₀ : Quiet S (plane h (Y₀ x) E F b.toSL2R 0) := by
    change Quiet S (E (π₀ (F.symm (diskLift b.toSL2R 0))))
    rw [hz]; exact hq
  have hw := plane_equations hx.1 S G hg hb H' hl
  have hh := plane_quiet hx.1 S G hg hb H' hl (mem_ball_self one_pos) hq₀
  obtain ⟨μ,d,hμ,h₀,hd,hsm,hH⟩ := hw.data (hl.mono fun _ h => ⟨h.1,h.2.1⟩) hh
  have ht := (c₀).continuous.tendsto x
  have ha : AnalyticAt ℝ (μ ∘ (c₀)) x :=
    hμ.comp (f := (c₀)) ((c₀).toContinuousLinearMap.analyticAt x)
  have hH' : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ (c₀ y)) d := by
    filter_upwards [ht.eventually hH] with y hy
    simpa only [H',Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hy
  refine ⟨⟨E,F,b,calibratedLift b F L,calibrated b F L r,r₀,hx,S,G,hg,hq,hb,he,ho,
    ?_,calibrated_map_regular b F L ha h₀ hd (ht.eventually hsm) hH',?_,?_⟩,
    fun y => calibration_origin b F L y⟩
  · refine calibrated_regular (r₀ := r₀) b F L he (hu.mono fun _ h => h.1)
      ha h₀ hd (ht.eventually hsm) hH' ?_
    intro a lift₀ _ hA
    let z := diskOrbit b.toSL2R lift₀ b 1
    have hz' : z ∈ 𝔻₀ := mem_ball_zero_iff.mpr (diskOrbit_mem _ _ _ _)
    have hq' : Quiet S (plane h (Y₀ x) E F b.toSL2R z) := by
      exact (congrArg (Quiet S ∘ E)
        (diskOrbit_reference b.toSL2R F b he hA 1)).mpr hq
    have hm := plane_quiet hx.1 S G hg hb H' hl hz' hq'
    have hc : Tendsto (fun v : V × ℂ => (c₀ v.1,v.2)) (𝓝 (x,z)) (𝓝 (c₀ x,z)) :=
      (ht.comp (continuousAt_fst (p := (x,z))).tendsto).prodMk_nhds
        (continuousAt_snd (p := (x,z))).tendsto
    filter_upwards [hc.eventually hm] with v hv
    simpa only [H',Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hv
  · filter_upwards [hu] with y hy
    intro a z
    rw [calibrated_action]
    change calibration b F L y • L y ((a : PSL2) • z) =
      calibration b F L y • ((r y).val.hom a •
        ((calibration b F L y)⁻¹ • calibration b F L y • L y z))
    rw [inv_smul_smul, hy.1]
  filter_upwards [hu] with y hy
  obtain ⟨hs', J, hj, hb', hJ⟩ := hy.2
  exact ⟨hs', J, uniformization_congr hj (calibrated_class b F L r y),
    hb'.rotate h _ (calibration b F L y), hJ⟩

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
