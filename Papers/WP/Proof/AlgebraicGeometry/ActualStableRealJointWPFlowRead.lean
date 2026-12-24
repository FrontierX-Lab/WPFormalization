import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowSurface

/-! The curvature and exterior derivative readings in actual uniformized families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Surface.Sphere Relative Origin
open Extension

variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "d₄" => WP.dimension g n
local notation "c₄" => complexify (WP.dimension g n)
local notation "J₄" => Hermitian.J (WP.dimension g n)
local notation "V₄" => RealModel (WP.dimension g n)
local notation "ν₄" => markedMetric h₄

variable (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
    (hW : AdaptedWindows W) {i : Index (families hr)}
    {p : RealModel (WP.dimension g n)} (hp : p ∈ smoothOpen hr i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling

local notation "W₄" => Deck (Subtype.val (actualWPReference g n h₄))
local notation "P₄" => actualWPPeripheral g n h₄
local notation "D₄" => actualWPPants g n h₄
local notation "Gₜ" t:max => PeripheralSystem.generator (P₄) t



local notation "Raw" => WP.V5.Local.BorderedWP.MarkedRepresentation (P₄) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains hr) i (c₄ z)

theorem marked_read (hm : FlatAtSites h₄ (specialSites h₄) μ)
    (j : Fin d₄) (R : Cut (D₄) j) (hf : ∀ a ∈ ends R, ForwardEnd (P₄) a)
    (hl : (ends R).length = n) :
    let N := markedScalar μ hW (flat_nodes h₄ hm)
    ∀ k, ∀ x ∈ smoothOpen hr k, ∃ (f : V₄ → Raw) (h₁ : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ k z).prestable.projection,
        UniformizedBy hr (Yₙ k z) (f z)) ∧
      ∀ v w, N.metrics.curvature 0 k x ![v, w] =
        -surfaceFunctional h₁ R (fun a ha => (hf a ha).peripheral) w v := by
  intro N k x hx
  let _ := hx.2
  obtain ⟨flow,_,ht⟩ := marked_surface μ hW hx
  refine ⟨flow.f,flow.regular,?_,fun v w => ?_⟩
  · filter_upwards [flow.target] with y hy
    obtain ⟨hs,_,hu,_⟩ := hy
    exact ⟨hs,hu⟩
  exact (N.curvature_apply k hx v w).trans (ht j R hf hl v w)

theorem marked_ext_read (hm : FlatAtSites h₄ (specialSites h₄) μ)
    (j : Fin d₄) (R : Cut (D₄) j) (hf : ∀ a ∈ ends R, ForwardEnd (P₄) a)
    (hl : (ends R).length = n) :
    let N := markedScalar μ hW (flat_nodes h₄ hm)
    ∀ k, ∀ x ∈ smoothOpen hr k, ∃ (f : V₄ → Raw) (h₁ : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ k z).prestable.projection,
        UniformizedBy hr (Yₙ k z) (f z)) ∧
      ∀ v w, extDeriv ((N.metrics.connections.potential 0).form k) x ![v, w] =
        -surfaceFunctional h₁ R (fun a ha => (hf a ha).peripheral) w v := by
  intro N k x hx
  obtain ⟨f,h₁,ht,hv⟩ := marked_read μ hW hm j R hf hl k x hx
  refine ⟨f,h₁,ht,fun v w => ?_⟩
  rw [N.metrics.connections.derivative 0 k hx]
  exact hv v w

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
