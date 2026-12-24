import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneVerticalPartial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSquare

/-! The squared hyperbolic norm is smooth on each actual smooth marked chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation

local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (base))
local notation "fr" => FramedChart.frames (domains h₊ j) 0
local notation "frame" y:max => fibreFrame (LocalChart.point coords y) fr
local notation "π" y:max => pullback.fst pr (LocalChart.point coords y)

open Physical.SmoothCurves

include hx

set_option maxHeartbeats 600000 in
-- The scalar formula and the parameter derivative are compared in the actual moving chart.
theorem local_square (U : UniformizesCurves hr) (hv : x ∈ valid h₊ j)
    (hi : (S.disk i).point 0 = (Y).prestable.marks 0) :
    ContDiffAt ℝ ∞ (Drop.hyperbolicSquare hr U j) x := by
  obtain ⟨G,a',L,hG,hM,hL,ha⟩ := rise hr hx S hv
  obtain ⟨ha',ha₀,hmark⟩ := ha i
  obtain ⟨F,hF,hF₀,hd,hc,hk⟩ := smooth_factor hr hx S i a' G hG hM L hL hi ha' ha₀
  have h := (genuine hx S i (mem_ball_self (S.disk i).small.pos)).self_of_nhds
  obtain ⟨f,hf,hb⟩ := aligned hr h ha' ha₀ (hmark 0 hi)
  let d := fun y : V => fderiv ℂ f (y,0) (0,1)
  have hu : AnalyticAt ℂ (fun y => fderiv ℂ f (y,0)) x :=
    hf.fderiv.comp (f := fun y => (y,0)) (analyticAt_id.prod analyticAt_const)
  have hh : AnalyticAt ℂ d x :=
    ((ContinuousLinearMap.apply ℂ ℂ (0,1) : ((V × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt _).comp hu
  let D := fun y => 4 * (‖deriv (L y) 0‖ ^ 2 * ((‖deriv F 0‖ ^ 2)⁻¹ * ‖d y‖ ^ 2))
  have he : Drop.hyperbolicSquare hr U j =ᶠ[𝓝 x] fun y => 1 / D y := by
    filter_upwards [hk,hb,(continuousAt_id.prodMk continuousAt_const).eventually
      hf.eventually_analyticAt] with y hy hy' hg
    obtain ⟨hY,h₁,h₂,h₃,h₄⟩ := hy
    obtain ⟨hf₀,D',l,b,hz,ha',hd',he'⟩ := hy'
    have hv : d y = deriv (fun z => f (y,z)) 0 := Division.vertical hg
    unfold D
    rw [hv]
    exact disk_square hr U hF hF₀ hd h₁ h₂ h₃ h₄
      (hg.comp (f := fun z => (y,z)) (analyticAt_const.prod analyticAt_id)) hf₀ D' l b
      hz ha' hd' he'
  have hp := Drop.square_positive hr U j hv
  rw [he.self_of_nhds] at hp
  have hn : D x ≠ 0 := by intro ho; simp [ho] at hp
  have hD : ContDiffAt ℝ ∞ D x := contDiffAt_const.mul
    (hc.mul (contDiffAt_const.mul ((hh.contDiffAt.restrict_scalars ℝ).norm_sq ℂ)))
  exact (contDiffAt_const.div hD hn).congr_of_eventuallyEq he

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
