import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPeriodActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedPrimitive

/-! The actual Levi form and the Goldman surface functional in arbitrary genus. -/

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


theorem marked_surface :
    letI := hp.2
    ∃ flow : Surface.Path.MarkedFlow h₄ i p, Surface.Path.MarkedFlow.Control h₄ i flow ∧
      ∀ (j : Fin d₄) (R : Cut (D₄) j) (hf : ∀ a ∈ ends R, ForwardEnd (P₄) a),
        (ends R).length = n → ∀ a b : V₄, hessian j₄ (Fₙ i) a b p =
          -surfaceFunctional flow.regular R (fun a ha => (hf a ha).peripheral) b a := by
  let _ := hp.2
  obtain ⟨flow,h⟩ := Surface.Path.controlled_flow h₄ i p hp
  obtain ⟨S,he⟩ := marked_levi_trace μ hW hp
  refine ⟨flow,h,fun j R hf hl a b => ?_⟩
  rw [he]
  by_cases hn : 0 < n
  · obtain ⟨z,hz⟩ := pointed_cup hn (velocity_cocycle flow.regular a)
      (velocity_cocycle flow.regular b)
    rw [actual_native_trace flow hp.1 S a b h hz,surface_all_ends flow.regular R hf hl a b hz]
  have hn' : n = 0 := by omega
  subst n
  exact flow.closed_native h hp.1 S R _ (List.length_eq_zero_iff.mp hl) a b

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
