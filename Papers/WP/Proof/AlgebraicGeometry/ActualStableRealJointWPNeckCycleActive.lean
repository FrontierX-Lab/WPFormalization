import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortLifted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnNear

/-! Joint continuity and independence of the lifted marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y
open Filling.Developing.Mirror

local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0


open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource ShortExit


theorem active_joint (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (x : X₀) (hx : pairMoment 0 t.succ (π₀ x) < turnRadius ^ 2 / 2) (a : ℝ) :
    ContinuousAt (fun w : X₀ × ℝ => pairTurn h₁ 0 t.succ w.2 w.1) (x,a) := by
  obtain ⟨D,B,j,_,hc,hm⟩ := active_model h₁ hstable (Fin.succ_ne_zero t).symm x hx
  have h : Continuous (fun w : X₀ × ℝ => waistTurn B j w.2 w.1) := by
    apply B.chart.isInducing.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def,waistTurn_chart]
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun k => ?_)
    change Continuous (fun w : X₀ × ℝ => (B.chart w.1).val.2 k +
      if k = j then w.2 * cuff D j w.1 else 0)
    by_cases he : k = j <;> simp only [he,↓reduceIte] <;> fun_prop
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually hm] with y hy
  exact hy.2.2.2 _

theorem active_congr (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    {m m' : X₀} (h : π₀ m = π₀ m') (a : ℝ) :
    π₀ (pairTurn h₁ 0 t.succ a m) = π₀ (pairTurn h₁ 0 t.succ a m') := by
  let C := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  obtain ⟨b,rfl⟩ := (C.orbit_fibres _ _).mp h
  exact (C.orbit_fibres _ _).mpr
    ⟨b,pairTurn_marking h₁ hstable (Fin.succ_ne_zero t).symm C b a m⟩

theorem reflected_point_congr (s : MulAut β) (T : ℍ ≃ₜ ℍ)
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    {r r' : Raw} (h : toModuli r = toModuli r') : toModuli (τ r) = toModuli (τ r') := by
  let C := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  obtain ⟨A',ha⟩ := mirror_action (P₁) C s T ht he τ hτ
  obtain ⟨b,hb⟩ := (C.orbit_fibres (toMarkedClass r) (toMarkedClass r')).mp h
  refine (C.orbit_fibres (toMarkedClass (τ r)) (toMarkedClass (τ r'))).mpr ⟨A' b,?_⟩
  rw [← ha,hb,classReflection_mk]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
