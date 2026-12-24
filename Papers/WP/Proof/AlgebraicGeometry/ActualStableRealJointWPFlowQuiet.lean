import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowFibre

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

open Physical.Holonomy.Goldman.Periods.Filling.Developing

def Quiet (u : X) : Prop := ∀ᶠ v in 𝓝 u, weights S v = weights S u

def PositiveAt (G : F₀) (u : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ [Smooth (Z y).prestable.projection]
    (J : X ≃ₜ Y₁ y), (∀ v, (A y) (J v) = G y v) → PositiveGerm J u

theorem positive_at (G : F₀) (h : u₀ G) {u : X} (hu : Quiet S u) : PositiveAt G u := by
  obtain ⟨l,w,hw,rfl⟩ := cover S u
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S l G h hw
  let R := diskChart hr Y (S.disk l)
  let b := fun q : V × ℂ => (q, weights S ((p l) w))
  let f := T ∘ b
  have ha : AnalyticAt ℂ f (x,w) := hT.comp (f := b) (analyticAt_id.prod analyticAt_const)
  have hf : f (x,w) = w := ht.self_of_nhds
  have hw' : w ∈ R.target := ball_subset_ball (S.disk l).small_lt.le hw
  have hc : ContinuousAt (p l) w := R.symm.continuousAt hw'
  have he : ∀ᶠ q in 𝓝 (x,w), G q.1 ((p l) q.2) = (H l) (q.1, f q) := by
    filter_upwards [hg,continuousAt_snd.eventually (hc.eventually hu)] with q hq hq'
    rw [hq,show f q = T (sample S l q) from
      congrArg T (Prod.ext rfl hq'.symm)]
  have hv := (continuousAt_fst.prodMk ha.continuousAt).tendsto
  change Tendsto (fun q : V × ℂ => (q.1,f q)) (𝓝 (x,w)) (𝓝 (x, f (x,w))) at hv
  rw [hf] at hv
  have hm := he.eventually_nhds.and
    (ha.eventually_analyticAt.and (hv.eventually (genuine hx S l hw)))
  have hm' : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 w, (∀ᶠ q in 𝓝 (y,z),
      G q.1 ((p l) q.2) = (H l) (q.1, f q)) ∧ AnalyticAt ℂ f (y,z) ∧
      (germ) (H l) (Q l) (y,f (y,z)) := by
    rw [nhds_prod_eq] at hm
    exact hm.curry
  filter_upwards [hm',(coords).isOpen.eventually_mem hx] with y hy hy' hsm J hJ
  have hr' : ((p l) w) ∈ R.source := R.map_target hw'
  have ht' := (R.continuousAt hr').tendsto
  rw [show R ((p l) w) = w from R.right_inv hw'] at ht'
  filter_upwards [R.open_source.eventually_mem hr',ht'.eventually hy] with v h₁ h₂
  have h₃ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (J ∘ (p l)) (R v) := by
    have h₄ : Tendsto (fun z : ℂ => (y,z)) (𝓝 (R v)) (𝓝 (y,R v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine via_regular hy' (f := fun z => f (y,z)) h₂.2.2
      (h₂.2.1.comp (f := fun z : ℂ => (y,z)) (analyticAt_const.prod analyticAt_id))
      (J.continuous.continuousAt.comp (R.symm.continuousAt (R.map_source h₁))) ?_
    filter_upwards [h₄.eventually h₂.1] with z hz
    exact hz.symm.trans (hJ _).symm
  have hs : R ∈ maximalAtlas 𝓘(ℂ) ∞ X := subset_maximalAtlas (in_atlas hr Y (S.disk l))
  apply (h₃.comp v (contMDiffAt_of_mem_maximalAtlas hs h₁)).congr_of_eventuallyEq
  filter_upwards [R.open_source.eventually_mem h₁] with v' hv'
  exact congrArg J (R.left_inv hv').symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
