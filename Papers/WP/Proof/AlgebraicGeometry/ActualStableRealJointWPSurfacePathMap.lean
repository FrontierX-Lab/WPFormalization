import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathLift

/-! Restriction of parameter preserving homeomorphisms to fibres. -/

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

theorem maps_le {E F Z : Type*} {s : Filter E} {t : Filter F}
    {a : E → Z} {b : F → Z}
    {c : E → F} (hc : Tendsto c s t) (h : ∀ᶠ p in s, a p = b (c p)) :
    map a s ≤ map b t := by
  rw [map_congr (show a =ᶠ[s] b ∘ c from h), ← Filter.map_map]
  exact map_mono hc

variable {E : Type} [NormedAddCommGroup E]
  {q : E × ℂ} (e : OpenPartialHomeomorph (E × ℂ) (E × ℂ))

theorem slice_open (he : ∀ q, (e q).1 = q.1) (hq : q ∈ e.source) :
    map (fun z => (e (q.1,z)).2) (𝓝 q.2) = 𝓝 (e q).2 := by
  apply le_antisymm
  · exact ((e.continuousAt hq).comp
      (continuousAt_const.prodMk continuousAt_id)).snd.tendsto
  · have hu : Tendsto (fun w => ((e q).1,w)) (𝓝 (e q).2) (𝓝 (e q)) :=
      continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
    have ht := (e.symm.continuousAt (e.map_source hq)).tendsto.comp hu
    rw [e.left_inv hq] at ht
    refine (show Filter.map id (𝓝 (e q).2) = 𝓝 (e q).2 from Filter.map_id).symm.le.trans ?_
    apply maps_le (continuousAt_snd.tendsto.comp ht)
    filter_upwards [hu.eventually (e.open_target.eventually_mem (e.map_source hq))] with w hw
    let p₀ := ((e q).1,w)
    have h := e.right_inv (show p₀ ∈ e.target from hw)
    have h₁ : q.1 = (e.symm p₀).1 := by rw [← he (e.symm p₀), h]; exact (he _).symm
    exact (congrArg Prod.snd ((congrArg e (Prod.ext h₁ rfl :
      (q.1,(e.symm p₀).2) = e.symm p₀)).trans h)).symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
