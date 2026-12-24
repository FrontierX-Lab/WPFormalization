import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleInvariantWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleSmaller
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleWindow

/-! Invariant angular weights on an actual collision chart. -/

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

set_option maxHeartbeats 1400000 in
-- Small complete turns stay in the chosen neighbourhood, with a local common period.
theorem physical_weight (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (p : V → N₀) (b : V → ℝ → V) (L : Set V) (hL : L ∈ 𝓝 x)
    (hp : ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r))
    (hb : ∀ y ∈ L, Smooth (Y₁ y).prestable.projection →
      y ∈ U₀ ∧ b y 0 = y ∧ Continuous (b y) ∧ ∀ a, ContinuousAt (uncurry b) (y, a) ∧
      b y a ∈ U₀ ∧ Smooth (Y₁(b y a)).prestable.projection ∧
      (∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) a m) = p (b y a)) ∧
      ∀ d, b (b y a) d = b y (d + a))
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ ∃ w : V → ℝ, (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ W, w y = 1) ∧ (∀ y ∉ U, w y = 0) ∧
      (∀ y ∈ U₀, Smooth (Y₁ y).prestable.projection → ContinuousAt w y ∧
        RegularRead hr p (fun z => (w z : ℂ)) y) ∧
      ∀ y ∈ L, Smooth (Y₁ y).prestable.projection → ∀ a, w (b y a) = w y := by
  obtain ⟨q,O,ho,hn,hq,hO,hc,hi⟩ :=
    active_window hr i hstable hx t hz hs s T hT ht he τ hτ L hL
  have eq (y) (hy : y ∈ O) : p y = q y := by
    obtain ⟨_,hy',hsm,_⟩ := hO y hy
    obtain ⟨r,hf⟩ := uniformizes h₁ (Y₁ y)
    exact (hp y hy' hsm r hf).trans (hq y hy' hsm r hf).symm
  have hc' (y) (hy : y ∈ O) :
      ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2 := by
    refine ⟨(hc y hy).1.congr_of_eventuallyEq ((ho.eventually_mem hy).mono eq),?_⟩
    rw [eq y hy]
    exact (hc y hy).2
  have hi' (y) (hy : y ∈ O) : ∃ W ∈ 𝓝 y, InjOn p W := by
    obtain ⟨W,hW,hiW⟩ := hi y hy
    exact ⟨W ∩ O,inter_mem hW (ho.mem_nhds hy),fun u hu v hv h =>
      hiW hu.1 hv.1 ((eq u hu.2).symm.trans (h.trans (eq v hv.2)))⟩
  let G := {y : V | y ∈ U₀ ∧ Smooth (Y₁ y).prestable.projection}
  have hG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hs'⟩
    have hy' : (R₀).symm y ∈ smoothOpen h₁ i := by
      constructor
      · rw [(R₀).apply_symm_apply]
        exact ((Drop.select hr).choose i).inside hy
      rw [(R₀).apply_symm_apply]
      exact hs'
    filter_upwards [(Q i).coordinates.isOpen.mem_nhds hy,
      (R₀).symm.continuous.continuousAt.eventually
        ((smooth_open h₁ i).eventually_mem hy')] with z hz' hz''
    have h' := hz''.2
    rw [(R₀).apply_symm_apply] at h'
    exact ⟨hz',h'⟩
  have hsub : O ⊆ G ∩ L := fun y hy =>
    ⟨⟨(hO y hy).2.1,(hO y hy).2.2.1⟩,(hO y hy).1⟩
  have ht' (D : Set V) (hD : D ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, y ∈ G →
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ z in 𝓝 y, z ∈ O ∧ Periodic (b z) (k : ℝ) ∧
        ∀ a, b z a ∈ O ∩ D := by
    have hn' : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O ∩ D :=
      (hn.and (show ∀ᶠ y in 𝓝 x, y ∈ D from hD)).mono fun _ h h' => ⟨h.1 h',h.2⟩
    have hsmall := smaller_window hr i hstable hx t hz hs s T hT ht he τ hτ p (O ∩ D) hn' hp
      (fun y hy => (hO y hy.1).2.2.2) b (by
        intro y hy
        obtain ⟨hl,_,hsm,_⟩ := hO y hy.1
        obtain ⟨_,h₀,hc₀,h⟩ := hb y hl hsm
        exact ⟨h₀,hc₀,fun a => ⟨(h a).2.1,(h a).2.2.1,(h a).2.2.2.1⟩⟩)
    filter_upwards [hsmall] with y hy hg
    obtain ⟨k,hk,h⟩ := hy hg.2
    exact ⟨k,hk,h.mono fun z hz' => ⟨hz'.1.1,hz'.2⟩⟩
  have hm (y) (hy : y ∈ O) (a : ℝ) := (hb y (hO y hy).1 (hO y hy).2.2.1).2.2.2 a
  obtain ⟨W,hW,w,hw,h₁',h₀,hr',hinv⟩ := invariant_weight hr hstable t p b hG ho hsub hc' hi'
    (fun y hy a => ⟨(hm y hy a).1,(hm y hy a).2.2.2.1⟩) (by
      intro y hy
      obtain ⟨_,h₀,_,h⟩ := hb y hy.2 hy.1.2
      exact ⟨h₀,fun a => ⟨⟨(h a).2.1,(h a).2.2.1⟩,fun _ => (h a).2.2.2.2⟩⟩)
    ht' U hU
  exact ⟨W ∩ U,inter_mem hW hU,inter_subset_right,w,hw,fun _ hy => h₁' _ hy.1,h₀,
    fun _ hy hsm => hr' _ ⟨hy,hsm⟩,fun y hy hsm => hinv _ ⟨⟨(hb y hy hsm).1,hsm⟩,hy⟩⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
