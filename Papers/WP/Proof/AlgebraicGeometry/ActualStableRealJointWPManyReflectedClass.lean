import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPManyCentredClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorReversal

/-! Read the original sphere cuff class from a reflected pants atlas and its oriented cuts. -/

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


open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods.Reflection
open WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods.Filling.Developing.Mirror
open scoped UpperHalfPlane

theorem reflected_sphere_class (h : 2 < 2 * 0 + n) (hd : 0 < WP.dimension 0 n)
    (L : ℍ ≃ₜ ℍ) (e : MulAut (Deck (actualWPReference 0 n h).val))
    (ho : IsotopicToIdentity (L.trans vertical))
    (hL : ∀ a : Deck (actualWPReference 0 n h).val, ∀ y : ℍ,
      L ((a : PSL2) • y) = (e a : PSL2) • L y)
    (hg : ∀ i, IsConj ((actualWPPeripheral 0 n h).generator i)⁻¹
      (e ((actualWPPeripheral 0 n h).generator i)))
    (he : CuffReversal (actualWPPants 0 n h) e)
    (R : ∀ i, Cut (actualWPPants 0 n h) i)
    (hf : ∀ i, ∀ b ∈ ends (R i), ForwardEnd (actualWPPeripheral 0 n h) b)
    (hc : ∀ i, (ends (R i)).length = n) :
    CuffClass h ((2 * π ^ 2) • StableReal.Joint.logarithmic h) := by
  obtain ⟨q,rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3,by omega⟩
  let P := actualWPPeripheral 0 (q + 3) h
  let κ : MarkedRepresentation P 0 → MarkedRepresentation P 0 :=
    fun r => ⟨_,reversal_admissible P L e hL ho hg r⟩
  have hκ (r : MarkedRepresentation P 0) (b) :
      (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  obtain ⟨μ,hm⟩ := thick_metric h
  obtain ⟨W,hW⟩ := adapted_windows (frames h) h
  exact centred_sphere_class μ hW e κ hκ he hg R hf hc hd hm

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
