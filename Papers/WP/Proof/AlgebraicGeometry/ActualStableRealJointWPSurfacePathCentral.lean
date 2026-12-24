import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathInsert

/-! The displacement agrees with the identity on the centre fibre. -/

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

theorem local_form (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    ∃ T : core → ℂ, AnalyticAt ℂ T (s₀ (x, z)) ∧ T (s₀ (x, z)) = z ∧
      ∀ᶠ q in 𝓝 (x, z), G q.1 ((p i) q.2) = (H i) (q.1, T (s₀ q)) := by
  obtain ⟨T,hT,ht,hg⟩ := h i z hz
  refine ⟨T,hT,ht,?_⟩
  filter_upwards [hg] with q hq
  rwa [final_base] at hq

theorem centre (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    G x ((p i) z) = ((p i) z).point ≫ π₀ := by
  obtain ⟨T,_,ht,hg⟩ := local_form hx S i G h hz
  exact hg.self_of_nhds.trans (by rw [ht,through hx S i hz])

theorem local_identity (G : F₀) (h : u₀ G) (hz : z ∈ ball 0 (r i)) :
    ∃ T : core → ℂ, AnalyticAt ℂ T (s₀ (x, z)) ∧
      (∀ᶠ w in 𝓝 z, T (s₀ (x,w)) = w) ∧
      ∀ᶠ q in 𝓝 (x, z), G q.1 ((p i) q.2) = (H i) (q.1, T (s₀ q)) := by
  obtain ⟨T,hT,ht,hg⟩ := local_form hx S i G h hz
  refine ⟨T,hT,?_,hg⟩
  have hm : ContinuousAt (fun w => (x,w)) z := continuousAt_const.prodMk continuousAt_id
  have hs := (sample_smooth S i (q := (x,z)) hz).continuousAt
  have hn := (hT.continuousAt.comp hs).tendsto
  rw [Function.comp_apply,ht] at hn
  have hn' := tendsto_const_nhds (x := x) |>.prodMk_nhds (hn.comp hm.tendsto)
  have hr₀ := (genuine hx S i hz).self_of_nhds.2.1
  filter_upwards [isOpen_ball.eventually_mem hz, hm.eventually hg, hn'.eventually hr₀,
    hm.eventually hr₀] with w hw hg' hn₀ h₀
  change (Q i) ((H i) (x,T (s₀ (x,w)))) = (x,T (s₀ (x,w))) at hn₀
  rw [← hg', centre hx S i G h hw, ← through hx S i hw] at hn₀
  exact congrArg Prod.snd (hn₀.symm.trans h₀)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
