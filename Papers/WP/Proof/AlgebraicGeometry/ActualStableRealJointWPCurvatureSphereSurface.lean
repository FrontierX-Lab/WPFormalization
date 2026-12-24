import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePeriodActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedPrimitive

/-! The actual sphere Levi form is the negative of the peripheral pairing. -/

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

theorem sphere_residues (hn : 4 ≤ qₙ + 3) :
    letI := hp.2
    ∃ flow : Many.MarkedFlow h₄ i p, Many.MarkedFlow.Control h₄ i flow ∧ ∀ a b : V₄,
      let U₁ := velocity flow.regular a
      let U₂ := velocity flow.regular b
      ∃ z : W₄ → ℝ, cup (flow.f p) U₁ U₂ = diff z ∧
        hessian j₄ (Fₙ i) a b p =
          -∑ t, residue (flow.f p) U₁ U₂ z (ConjClasses.mk (Gₜ t)) := by
  let _ := hp.2
  obtain ⟨flow,h⟩ := Many.controlled_flow h₄ i hn p hp
  obtain ⟨S,he⟩ := sphere_levi_trace μ hW hp
  refine ⟨flow,h,fun a b => ?_⟩
  obtain ⟨z,hz⟩ := pointed_cup (show 0 < qₙ + 3 by omega)
    (velocity_cocycle flow.regular a) (velocity_cocycle flow.regular b)
  exact ⟨z,hz,(he a b).trans (actual_native_trace flow hp.1 S a b h hz)⟩

theorem sphere_surface (hn : 4 ≤ qₙ + 3) :
    letI := hp.2
    ∃ flow : Many.MarkedFlow h₄ i p, Many.MarkedFlow.Control h₄ i flow ∧
      ∀ (j : Fin d₄) (R : Cut (D₄) j) (hf : ∀ a ∈ ends R, ForwardEnd (P₄) a),
        (ends R).length = qₙ + 3 → ∀ a b : V₄, hessian j₄ (Fₙ i) a b p =
          -surfaceFunctional flow.regular R (fun a ha => (hf a ha).peripheral) b a := by
  let _ := hp.2
  obtain ⟨flow,h,he⟩ := sphere_residues μ hW hp hn
  refine ⟨flow,h,fun j R hf hl a b => ?_⟩
  obtain ⟨z,hz,hv⟩ := he a b
  rw [hv,surface_all_ends flow.regular R hf hl a b hz]

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
