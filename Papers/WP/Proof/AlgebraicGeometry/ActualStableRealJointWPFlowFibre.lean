import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowEndpoint

/-! Analyticity in the fibre variable when the weights are locally constant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable IsManifold
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
  (hx : x ∈ (domains hr j).coordinates.domain)
  [Smooth ((domains hr).curve j x).prestable.projection]
  (S : System (Drop.forget hr) ((domains hr).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g n) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains hr) j y
local notation "Y₁" y:max => Surface hr (Z y)
local notation "A" y:max => above (hr := hr) (j := j) (x := y)

include hx in
theorem via_regular {B : V × ℂ → place} {s : place → V × ℂ}
    {f : ℂ → ℂ} {u : ℂ → X} (h : (germ) B s (x, f z))
    (hf : AnalyticAt ℂ f z) (hu : ContinuousAt u z)
    (he : ∀ᶠ w in 𝓝 z, B (x, f w) = (A x) (u w)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u z := by
  obtain ⟨T⟩ := Drop.disk_system hr Y
  obtain ⟨l,w,hw,hw'⟩ := cover T (u z)
  let R := diskChart hr Y (T.disk l)
  have hw₀ : w ∈ R.target := ball_subset_ball (T.disk l).small_lt.le hw
  have hr₀ : u z ∈ R.source := hw' ▸ R.map_target hw₀
  have ht : R (u z) = w := by rw [←hw']; exact R.right_inv hw₀
  let Q' := (T.patch l).recover (comparisons hr) hx (dimension_succ hr) (atlas hr)
    (atlas (stable_succ hr))
  let b := fun t => (Q' (B (x,f t))).2
  obtain ⟨hg,hg',_⟩ := h.transition (genuine hx T l hw).self_of_nhds
    (by rw [through hx T l hw,hw']; exact he.self_of_nhds)
  have hb : AnalyticAt ℂ b z :=
    analyticAt_snd.comp (hg.comp (f := fun t => (x,f t)) (analyticAt_const.prod hf))
  have hb' : b z = w := congrArg Prod.snd hg'
  have hr' := (R.continuousAt hr₀).comp hu
  have hrt : Tendsto (R ∘ u) (𝓝 z) (𝓝 w) := ht ▸ hr'
  have hrt' : Tendsto (fun t => (x,R (u t))) (𝓝 z) (𝓝 (x,w)) :=
    tendsto_const_nhds.prodMk_nhds hrt
  have hm : R ∈ maximalAtlas 𝓘(ℂ) ∞ X := subset_maximalAtlas (in_atlas hr Y (T.disk l))
  have ht' : b z ∈ R.symm.source := hb'.symm ▸ hw₀
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hm ht').comp z
    (contMDiffAt_iff_contDiffAt.mpr hb.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [he,hrt'.eventually (genuine hx T l hw).self_of_nhds.2.1,
    hu.eventually (R.open_source.eventually_mem hr₀),
    hrt.eventually (isOpen_ball.eventually_mem hw)] with t het hgt hut hwt
  have hk := through hx T l hwt
  rw [show parametrization hr (T.disk l) ((R ∘ u) t) = u t from R.left_inv hut] at hk
  have hbt : b t = R (u t) := by
    unfold b
    rw [het,← show _ = (A x) (u t) from hk]
    exact congrArg Prod.snd hgt
  rw [Function.comp_apply,hbt,R.left_inv hut]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
