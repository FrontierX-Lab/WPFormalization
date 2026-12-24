import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathEquations

/-! The moving family is conformal on a fixed disk about the ordinary marked point. -/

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

theorem focal (G : F₀) (h : Marks hx S Finset.univ a G)
    (hi : (S.disk i).point 0 = (Y).prestable.marks 0)
    (ha : AnalyticAt ℂ (a i) x) (h₀ : a i x = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
      ∀ᶠ q in 𝓝 (x, (0 : ℂ)), G q.1 ((G₀ x) q.2) = (H i) (q.1, a i q.1 + f q.2) ∧
        (germ) (H i) (Q i) (q.1, a i q.1 + f q.2) := by
  let R := diskChart h₊ Y (S.disk i)
  have ht : (0 : ℂ) ∈ R.target := mem_ball_self (S.disk i).pos
  have he : R.symm 0 = (G₀ x) 0 := by
    rw [sheet_zero]
    exact Surface.ext ((param_point h₊ (S.disk i) (mem_ball_self (S.disk i).pos)).trans hi)
  have hs : (G₀ x) 0 ∈ R.source := he ▸ R.map_target ht
  let f := R ∘ (G₀ x)
  have hf : f 0 = 0 := by unfold f; rw [Function.comp_apply,← he,R.right_inv ht]
  have hd := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨hf',hn⟩ := sheet_regular hr Y (S.disk i) hd hs
  refine ⟨f,hf',hf,hn,?_⟩
  have hc : ContinuousAt f 0 := hf'.continuousAt
  have hq : ContinuousAt (fun q : V × ℂ => (q.1,f q.2)) (x,0) :=
    continuousAt_fst.prodMk (hc.comp (f := Prod.snd) (x := (x,0)) continuousAt_snd)
  have hg : ContinuousAt (fun q : V × ℂ => (q.1,a i q.1 + f q.2)) (x,0) :=
    continuousAt_fst.prodMk ((ha.continuousAt.comp continuousAt_fst).add
      (hc.comp (f := Prod.snd) (x := (x,0)) continuousAt_snd))
  have hu := hq.tendsto
  have hv := hg.tendsto
  simp only [hf,h₀,zero_add] at hu hv
  filter_upwards [hu.eventually (h i 0 hi),
    hv.eventually (genuine hx S i (mem_ball_self (S.disk i).small.pos)),
    continuousAt_snd.eventually ((sheet_smooth hr Y hd).continuousAt.eventually
      (R.open_source.eventually_mem hs))] with q hq' hg' hs'
  rw [final_base] at hq'
  exact ⟨(congrArg (G q.1) (R.left_inv hs').symm).trans hq',hg'⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
