import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathFocus
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathFactor

/-! Smooth variation of the disk derivative at a moving ordinary marked point. -/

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

set_option maxHeartbeats 500000 in
-- Two families of charts and their common disk are instantiated along the moving marked section.
theorem smooth_factor (G : F₀) (h : u₀ G) (hM : Marks hx S Finset.univ a G)
    (L : V → ℂ → ℂ) (hL : Disks hr G L)
    (hi : (S.disk i).point 0 = (Y).prestable.marks 0)
    (ha : AnalyticAt ℂ (a i) x) (h₀ : a i x = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun y => ‖deriv (L y) 0‖ ^ 2) x ∧
      ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Z y).prestable.projection), AnalyticAt ℂ (L y) 0 ∧
        deriv (L y) 0 ≠ 0 ∧ L y 0 = 0 ∧
        ∀ᶠ z in 𝓝 0, (A y) ((G₀ y) (L y z)) = (H i) (y, a i y + f z) := by
  obtain ⟨f,hf,hf₀,hd,hg⟩ := focal hr hx S i a G hM hi ha h₀
  have hq : ∀ᶠ q : V × ℂ in 𝓝 (x,(0 : ℂ)), DifferentiableAt ℂ (L q.1) q.2 := by
    filter_upwards [eventually_eventually_nhds.mpr hg,continuousAt_fst.eventually hL,
      continuousAt_snd.eventually hf.eventually_analyticAt,
      continuousAt_snd.eventually (ball_mem_nhds _ one_pos)] with q hq hl hq' hz
    obtain ⟨_,⟨u,hu⟩,hY,hy,he⟩ := hl
    obtain ⟨hm,hh,_⟩ := homeo_at hu
    have ht : Tendsto (fun t => (q.1,t)) (𝓝 q.2) (𝓝 q) :=
      continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
    obtain ⟨B,hB,hB'⟩ := sheet_post hr hy (F := fun t => a i q.1 + f t)
      (hh.continuousAt (isOpen_ball.mem_nhds hz)) (hm hz) hq.self_of_nhds.2
      ((ht.eventually hq).mono fun t ht' => ht'.1.symm.trans (he t))
    have hu : DifferentiableAt ℂ (fun t => a i q.1 + f t) q.2 :=
      (differentiableAt_const _).add hq'.differentiableAt
    exact (hB.differentiableAt.comp q.2 (f := fun t => a i q.1 + f t) hu).congr_of_eventuallyEq hB'
  have hw := equations hr hx S G h L hL
  obtain ⟨hc,hk⟩ := hw.factor (hL.mono fun _ h => ⟨h.1,h.2.1⟩) hq
  refine ⟨f,hf,hf₀,hd,hc,?_⟩
  filter_upwards [hk,hL,(continuousAt_id.prodMk continuousAt_const).eventually
    (eventually_eventually_nhds.mpr hg)] with y hy hl hv
  obtain ⟨h₁,_,hY,_,he⟩ := hl
  refine ⟨hY,hy.1,hy.2,h₁,?_⟩
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hv] with z hz
  exact (he z).symm.trans hz.1

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
