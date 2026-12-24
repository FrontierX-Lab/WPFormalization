import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowAnchor

/-! The lifted family chart is holomorphic and unramified on its vertical disks. -/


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

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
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

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

theorem MarkedFlow.regular_branch (hc : MarkedFlow.Control h i flow)
    (ha : flow.Anchor w z B t a) : flow.Reads w z B t a := by
  obtain ⟨hl, _⟩ := flow.centered_motion hc
  have hw : w ∈ 𝔻₀ := ha.1 ▸ ha.2.self_of_nhds.2.2.1
  have ht : Tendsto (fun q => (q.1, a q)) (𝓝 (a₀, z)) (𝓝 (a₀, w)) := by
    rw [← ha.1]
    exact continuousAt_fst.tendsto.prodMk_nhds ha.2.self_of_nhds.2.1.continuousAt.tendsto
  refine ⟨ha, ?_⟩
  filter_upwards [ha.2.eventually_nhds, continuousAt_fst.eventually hl,
    ht.eventually (flow.smooth_transit hc hw)] with q hq hy hs
  obtain ⟨hg, hd, hu, _⟩ := hq.self_of_nhds
  have hv : Tendsto (fun u => (q.1, u)) (𝓝 q.2) (𝓝 q) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  obtain ⟨_, ⟨e, he⟩, hY, E, U, T, hy', hb, h₁⟩ := hy
  have hr := homeo_at he
  let L := fun u => flow.diskMap q.1 (a (q.1, u))
  have hL : ContinuousAt L q.2 :=
    (hr.2.1.continuousAt (isOpen_ball.mem_nhds hu)).comp
      (f := fun u => a (q.1, u)) (hd.continuousAt.comp (f := fun u => (q.1, u))
        (continuousAt_const.prodMk continuousAt_id))
  have h₂ := hv.eventually hq
  obtain ⟨K, hK, hK'⟩ := plane_post (T₀ := T) hy' hb (L := L) (F := id) hL
    (hr.1 hu) hg (h₂.mono fun u hu' => hu'.2.2.2.symm.trans (h₁ _))
  have hl' : AnalyticAt ℂ L q.2 :=
    (show AnalyticAt ℂ (K ∘ id) q.2 from hK).congr hK'.symm
  have hm : ContDiffAt ℂ ω inverseCayley (L q.2) := by
    unfold inverseCayley
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id)
      (one_sub_ne_zero_of_norm_lt_one _ (diskMove_mem _ _ _ _ _))
  have he' : Liouville.fibreMap (flow.branch a) q = inverseCayley ∘ L :=
    funext fun _ => flow.transit_eq _ _
  have hk : AnalyticAt ℂ (Liouville.fibreMap (flow.branch a) q) q.2 := by
    rw [he']; exact hm.analyticAt.comp hl'
  refine ⟨hs.comp q (f := fun p => (p.1, a p)) (contDiffAt_fst.prodMk hd),
    (flow.transit _ _).im_pos, hk.differentiableAt, ?_⟩
  apply Uniformization.deriv_ne_zero_of_injOn hk
    (inter_mem h₂ (hv.eventually hg.2.1))
  intro u hu₀ v hv₀ he₀
  have hh : a (q.1, u) = a (q.1, v) :=
    flow.transit_inj q.1 hu₀.1.2.2.1 hv₀.1.2.2.1 (UpperHalfPlane.ext he₀)
  have hh' : B (q.1, u) = B (q.1, v) :=
    hu₀.1.2.2.2.symm.trans ((congrArg (flow.G q.1 ∘ flow.projection) hh).trans hv₀.1.2.2.2)
  exact congrArg Prod.snd (hu₀.2.symm.trans ((congrArg t hh').trans hv₀.2))

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
