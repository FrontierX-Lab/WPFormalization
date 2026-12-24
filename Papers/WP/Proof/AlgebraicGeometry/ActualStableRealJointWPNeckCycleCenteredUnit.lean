import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleUnit

/-! The circle character retains its mean correction after forgetting the chosen logarithm. -/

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


local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem centered_unit (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, ∃ (b : V → ℝ → V) (B : V → ℝ),
    let f := fun y => Cycles.unitPhase ((sectionAt hr t).coord i ((R₀).symm y)) (B y)
    ∀ y ∈ O, Smooth (Y₁ y).prestable.projection →
      ContinuousAt B y ∧ b y 0 = y ∧ Continuous (b y) ∧
      ContinuousAt f y ∧ ‖f y‖ = 1 ∧
      Cycles.Centered (b y) (fun z => (sectionAt hr t).coord i ((R₀).symm z)) (B y) ∧
      (∃ m : X₀, ∀ a, ContinuousAt (uncurry b) (y,a) ∧ b y a ∈ U ∧ b y a ∈ U₀ ∧
        ∃ (_ : Smooth (Y₁(b y a)).prestable.projection) (r : Raw),
          UniformizedBy h₁ (Y₁(b y a)) r ∧
          toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a m)) ∧
      ∀ a, b y a ∈ O → (∀ d, b (b y a) d = b y (d+a)) ∧
        f (b y a) = f y * Complex.exp ((a : ℂ) * Ω) := by
  obtain ⟨O,hO,b,H,B,h⟩ := corrected_turn hr i hstable hx t hz hs s T hT ht he τ hτ U hU
  refine ⟨O,hO,b,B,?_⟩
  intro f y hy hsm
  obtain ⟨hB,h₀,hb,hH,⟨k,hk,hper,hc,hq⟩,⟨m,hm⟩,hg⟩ := h y hy hsm
  have he : Complex.exp (H y 0) = (sectionAt hr t).coord i ((R₀).symm y) := by
    simpa only [h₀] using (hm 0).2.1
  have hn := he ▸ Complex.exp_ne_zero (H y 0)
  refine ⟨hB,h₀,hb,?_,Cycles.norm_unitPhase hn _,
    ⟨H y,k,hH,fun a => (hm a).2.1,by exact_mod_cast hk,hper,hc,hq⟩,
    ⟨m,fun a => ⟨(hm a).1,(hm a).2.2⟩⟩,?_⟩
  · refine Cycles.continuousAt_unitPhase (z := fun z => (sectionAt hr t).coord i
      ((R₀).symm z)) ?_ hn hB
    have h₁' : y ∈ U₀ := by simpa only [h₀] using (hm 0).2.2.2.1
    rw [show (fun z => (sectionAt hr t).coord i ((R₀).symm z)) = (F).density i t from
      funext fun z => congrArg ((F).density i t) ((R₀).apply_symm_apply z)]
    exact ((F).analytic_density i t y h₁').continuousAt
  intro a ha
  exact ⟨(hg a ha).1,Cycles.unitPhase_shift he (hm a).2.1 (hg a ha).2⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
