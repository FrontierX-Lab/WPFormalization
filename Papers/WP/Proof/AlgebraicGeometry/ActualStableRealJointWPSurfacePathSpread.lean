import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathTarget
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathInject

/-! The induced maps on nearby compact fibres preserve all neighborhood filters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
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

def near (G : F₀) (y : V) (u : X) : Prop :=
  y ∈ (coords).domain → ∀ [Smooth (Z y).prestable.projection] (w : Y₁ y),
    G y u = (A y) w → map (G y) (𝓝 u) = map (A y) (𝓝 w)

theorem spread (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    ∀ᶠ q in 𝓝 (x, z), near (hr := hr) (j := j) (x := x) G q.1 ((p i) q.2) := by
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S i G h hz
  have hs := sample_smooth S i (q := (x,z)) hz
  have hc := (hT.contDiffAt (n := ∞)).restrict_scalars ℝ
  obtain ⟨e,he,he'⟩ := local_inverse (hc.comp _ hs) ht
  have hw := (e.continuousAt he).tendsto
  rw [he', show (T ∘ s₀) (x,z) = z from ht.self_of_nhds] at hw
  have hm := genuine hx S i hz
  filter_upwards [hw.eventually hm, e.open_source.eventually_mem he,
    eventually_eventually_nhds.mpr hg, continuousAt_snd.eventually (isOpen_ball.eventually_mem hz)]
    with q hq hu hf hq'
  intro hy hY w hw
  have hh : (e q).1 = q.1 := by rw [he']
  have hh' (u) := congrArg Prod.fst (he' u)
  have hm' : e q = (q.1, (e q).2) := Prod.ext hh rfl
  have hp : map (p i) (𝓝 q.2) = 𝓝 ((p i) q.2) :=
    (diskChart hr Y (S.disk i)).symm.map_nhds_eq
      (ball_subset_ball (S.disk i).small_lt.le hq')
  have hm₀ : G q.1 ((p i) q.2) = (H i) (e q) := by rw [he']; exact hf.self_of_nhds
  rw [hm'] at hq hm₀
  rw [← homeomorphic hy w hq (hm₀.symm.trans hw), ← hp, Filter.map_map]
  rw [← slice_open e hh' hu, Filter.map_map]
  apply Filter.map_congr
  have ht : Tendsto (fun v => (q.1,v)) (𝓝 q.2) (𝓝 q) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  filter_upwards [ht.eventually hf] with v hv
  simp only [Function.comp_apply, he']
  exact hv

theorem all_near (G : F₀) (h : u₀ G) : ∀ᶠ y in 𝓝 x, ∀ u,
      near (hr := hr) (j := j) (x := x) G y u := by
  have hm : ∀ᶠ y in 𝓝 x, ∀ u ∈ (Set.univ : Set X),
      near (hr := hr) (j := j) (x := x) G y u := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    obtain ⟨i,z,hz,rfl⟩ := cover S u
    obtain ⟨hR,hR'⟩ := local_read S i hz
    have hb := continuousAt_fst.tendsto.prodMk_nhds (hR.comp
      (continuous_snd.tendsto (x,(p i) z)))
    filter_upwards [hb.eventually (spread hx S i G h hz),continuousAt_snd.eventually hR']
      with q hq hq'
    rw [← hq']
    exact hq
  exact hm.mono fun _ hy u => hy u (mem_univ _)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
