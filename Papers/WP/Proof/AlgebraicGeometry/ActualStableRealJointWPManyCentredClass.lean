import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureSphereSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPManyReflectedCuffs

/-! The physical cusp pairing reads the logarithmic class for the centred sphere chart. -/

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
namespace Drop.Several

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
open Forget.Fibre Physical.Liouville Surface Surface.Sphere Surface.Sphere.Universal Relative Origin
open Extension

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "ν₄" => markedSphereMetric h₄

variable (μ : SourceMetric (stable_count qₙ)) {W : NormalWindows (frames (stable_count qₙ))}
    (hW : AdaptedWindows W) {i : Index (families (stable_count qₙ))}
    {p : RealModel (WP.dimension 0 (qₙ + 3))} (hp : p ∈ smoothOpen (stable_count qₙ) i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling

local notation "W₄" => Deck (Subtype.val (actualWPReference 0 (qₙ + 3) h₄))
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "D₄" => actualWPPants 0 (qₙ + 3) h₄
local notation "Gₜ" t:max => PeripheralSystem.generator (P₄) t

open Physical.Holonomy.Goldman.Periods.Reflection
open WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "C₄" => actualBorderedInversePrecompositionAction (P₄) 0
  (actualGeometricMarkingGroup (P₄))
local notation "F₄" => actualWPStableFN 0 (qₙ + 3) h₄ 0 (fun _ => le_rfl)

variable (e : MulAut (Deck (actualWPReference 0 (qₙ + 3) (stable_count qₙ)).val))
  (κ : MarkedRepresentation (actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)) 0 →
    MarkedRepresentation (actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)) 0)
  (hκ : ∀ (r : MarkedRepresentation (actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)) 0) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))
  (he : CuffReversal (actualWPPants 0 (qₙ + 3) (stable_count qₙ)) e)
  (hg : ∀ i, IsConj ((actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)).generator i)⁻¹
    (e ((actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)).generator i)))
  (R : ∀ i, Cut (actualWPPants 0 (qₙ + 3) (stable_count qₙ)) i)
  (hf : ∀ i, ∀ b ∈ ends (R i), ForwardEnd (actualWPPeripheral 0 (qₙ + 3) (stable_count qₙ)) b)
  (hc : ∀ i, (ends (R i)).length = qₙ + 3)

include hκ he hg hf hc μ hW in
theorem centred_sphere_class (hd : 0 < d₄) (hm : FlatAtSites h₄ (specialSites h₄) μ) :
    CuffClass h₄ ((2 * π ^ 2) • StableReal.Joint.logarithmic h₄) := by
  let N := sphereScalar μ hW (flat_nodes h₄ hm)
  let α := fun k => extDeriv ((N.metrics.connections.potential 0).form k)
  let j : Fin d₄ := ⟨0,hd⟩
  have hn : 4 ≤ qₙ + 3 := by unfold WP.dimension at hd; omega
  obtain ⟨J,hJ⟩ := Many.reflected_cuffs h₄ e κ hκ he hg (by omega) R hf hc j α (by
    intro k x hx
    let _ := hx.2
    obtain ⟨flow,_,ht⟩ := sphere_surface μ hW hx hn
    refine ⟨flow.f,flow.regular,?_,fun v w => ?_⟩
    · filter_upwards [flow.target] with y hy
      obtain ⟨hs,_,hu,_⟩ := hy
      exact ⟨hs,hu⟩
    dsimp only [α]
    rw [N.metrics.connections.derivative 0 k hx]
    exact (N.curvature_apply k hx v w).trans (ht j (R j) (hf j) (hc j) v w))
  exact ⟨_,mid_section (intrinsicFN (F₄)) e κ hκ,J,α,hJ,sphere_current μ hW hd hm⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
