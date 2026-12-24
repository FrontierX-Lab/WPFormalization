import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiCorrected

/-! Unit phases from corrected periods near arbitrary collisions. -/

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

set_option maxHeartbeats 850000 in
-- Return the angular correction as an ordinary chart function on the ambient vector space.
theorem corrected_turn_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, ∃ (b : V → ℝ → V) (H : V → ℝ → ℂ) (B : V → ℝ),
      ∀ y ∈ O, Smooth (Y₁ y).prestable.projection →
      ContinuousAt B y ∧ b y 0 = y ∧ Continuous (b y) ∧ Continuous (H y) ∧
      (∃ k : ℕ, 0 < k ∧ Periodic (b y) (k : ℝ) ∧ B y = Cycles.correction (H y) k ∧
        ∀ a, H y (a + (k : ℝ)) = H y a + ((k : ℝ) : ℂ) * Ω) ∧
      (∃ m : X₀, ∀ a, ContinuousAt (uncurry b) (y,a) ∧
        Complex.exp (H y a) = (sectionAt hr t).coord i ((R₀).symm (b y a)) ∧
        b y a ∈ U ∧ b y a ∈ U₀ ∧
        ∃ (_ : Smooth (Y₁(b y a)).prestable.projection) (r : Raw),
          UniformizedBy h₁ (Y₁(b y a)) r ∧
          toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a m)) ∧
      ∀ a, b y a ∈ O → (∀ d, b (b y a) d = b y (d+a)) ∧
        B (b y a) = B y + a - (H y a - H y 0).im / (2 * Real.pi) := by
  classical
  obtain ⟨O,ho,hn,M,b,H,B,hb,hB,h₀,hH,hk,ha,hg⟩ :=
    corrected_family_nodes hr i hstable hx t hz s T hT ht he τ hτ hnear U hU
  let W := {y : V | Smooth (Y₁ y).prestable.projection → y ∈ O}
  let a : V → ℝ → V := fun y => if h : y ∈ O then b ⟨y,h⟩ else 0
  let L : V → ℝ → ℂ := fun y => if h : y ∈ O then H ⟨y,h⟩ else 0
  let D : V → ℝ := fun y => if h : y ∈ O then B ⟨y,h⟩ else 0
  have ea (z : O) : a z.val = b z := dite_eq_left z.property
  have eL (z : O) : L z.val = H z := dite_eq_left z.property
  have eD (z : O) : D z.val = B z := dite_eq_left z.property
  refine ⟨W,hn,a,L,D,?_⟩
  intro y hy hs'
  let z : O := ⟨y,hy hs'⟩
  have e : a y = b z := ea z
  have e' : L y = H z := eL z
  have e'' : D y = B z := eD z
  refine ⟨Cycles.continuousAt_open_one ho hB eD z,?_,?_,?_,?_,?_,?_⟩
  · rw [e,h₀]
  · rw [e]
    exact hb.comp (continuous_const.prodMk continuous_id)
  · rw [e']
    exact (hH z).1
  · rw [e,e',e'']
    exact hk z
  · refine ⟨M z,fun u => ⟨Cycles.continuousAt_open_snd ho hb ea z u,?_⟩⟩
    rw [e,e']
    exact ⟨(hH z).2 u,ha z u⟩
  · rw [e,e',e'']
    intro u hu
    let w : O := ⟨b z u,hu (ha z u).2.2.choose⟩
    have ew : a (b z u) = b w := ea w
    have ew' : D (b z u) = B w := eD w
    rw [ew,ew']
    exact hg z w u rfl


theorem centered_unit_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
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
  obtain ⟨O,hO,b,H,B,h⟩ :=
    corrected_turn_nodes hr i hstable hx t hz s T hT ht he τ hτ hnear U hU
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

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
