import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiRestriction

/-! Correction by the primitive period across all boundary strata. -/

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
namespace Cycles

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

local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 M₁
local notation "B₁" => MappingClass (P₁) M₁
local notation "T₁" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "Pants" => ReferencePants (R₁) (P₁) g
local notation "Ve" => RealModel (WP.dimension g (n+1))

open Physical.Holonomy Physical.Origin.Observation

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem unitWinding_lift {f : ℝ → ℂ} (h : UnitWinding f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) :
    ∃ H : ℝ → ℂ, Continuous H ∧ (∀ a, Complex.exp (H a) = f a) ∧
      ∀ a, H (a + (k : ℝ)) = H a + ((k : ℝ) : ℂ) * Ω := by
  obtain ⟨H,_,hc,_,he,_⟩ := id h
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨H,hc,he,true_increment hc he hp ((unitWinding_iff hc he hk' hp).mp h)⟩

set_option maxHeartbeats 1500000 in
-- The logarithmic representative is compared to the analytic density in complex coordinates.
theorem corrected_family_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ O : Set V, IsOpen O ∧ (∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O) ∧
    ∃ (M : O → X₀) (b : O → ℝ → V) (H : O → ℝ → ℂ) (B : O → ℝ),
      Continuous (uncurry b) ∧ Continuous B ∧ (∀ z, b z 0 = z.val) ∧
      (∀ z, Continuous (H z) ∧ ∀ a,
        Complex.exp (H z a) = (sectionAt hr t).coord i ((R₀).symm (b z a))) ∧
      (∀ z, ∃ k : ℕ, 0 < k ∧ Periodic (b z) (k : ℝ) ∧ B z = Cycles.correction (H z) k ∧
        ∀ a, H z (a + (k : ℝ)) = H z a + ((k : ℝ) : ℂ) * Ω) ∧
      (∀ z a, b z a ∈ U ∧ b z a ∈ U₀ ∧
        ∃ (_ : Smooth (Y₁(b z a)).prestable.projection) (r : Raw),
          UniformizedBy h₁ (Y₁(b z a)) r ∧
          toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a (M z))) ∧
      ∀ z z' a, b z a = z'.val → (∀ d, b z' d = b z (d+a)) ∧
        B z' = B z + a - (H z a - H z 0).im / (2 * Real.pi) := by
  obtain ⟨O,ho,hn,M,b,hb,h₀,hper,hb',hw,hg⟩ :=
    winding_subfamily hr i hstable hx t hz s T hT ht he τ hτ hnear U hU
  let f : V → ℂ := fun y => (sectionAt hr t).coord i ((R₀).symm y)
  have ef : f = (F).density i t := funext fun y =>
    congrArg ((F).density i t) ((R₀).apply_symm_apply y)
  have hf : Continuous (uncurry fun z a => f (b z a)) := by
    change Continuous (f ∘ uncurry b)
    rw [ef]
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ((F).analytic_density i t (b w.1 w.2) (hb' w.1 w.2).2.1).continuousAt.comp
      (f := uncurry b) hb.continuousAt
  obtain ⟨H,B,hB,hH,hk,hs'⟩ := family_correction (fun z a => f (b z a))
    (fun z k => Periodic (b z) (k : ℝ)) hf (by
      intro z
      obtain ⟨k,hk,hper'⟩ := hper z
      have hp := hper'.self_of_nhds
      refine ⟨k,hk,hp,hper'.mono (fun _ h a => congrArg f (h a)),?_⟩
      exact unitWinding_lift (hw z) hk (fun a => congrArg f (hp a)))
  exact ⟨O,ho,hn,M,b,H,B,hb,hB,h₀,hH,hk,hb',fun z z' a e =>
    ⟨hg z z' a e,hs' z z' a (fun d => congrArg f (hg z z' a e d))⟩⟩
end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
