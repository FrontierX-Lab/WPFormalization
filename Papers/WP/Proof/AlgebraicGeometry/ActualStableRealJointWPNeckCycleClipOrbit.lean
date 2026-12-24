import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipContinuous

/-! An invariant regular cutoff on every full orbit in the chosen chart. -/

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


def orbitClip {Y : Type} (O : Set Y) (b : Y → ℝ → Y) (v : Y → ℂ) (y : Y) :=
  O.indicator (fun z => clip (timeMean (v ∘ b z))) y

theorem orbitClip_mem {Y : Type} (O : Set Y) (b : Y → ℝ → Y) (v : Y → ℂ) (y : Y) :
    orbitClip O b v y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : y ∈ O
  · rw [orbitClip,indicator_of_mem h]
    exact clip_mem _
  rw [orbitClip,indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

theorem orbitClip_zero {Y : Type} {O K : Set Y} {b : Y → ℝ → Y} {v : Y → ℂ}
    (h₀ : ∀ y ∈ O, b y 0 = y)
    (hs : ∀ y ∈ O, ∀ t, b y t ∈ O → ∀ a, b (b y t) a = b y (a + t))
    (hv : ∀ y, v y ≠ 0 → y ∈ O ∧ ∀ t, b y t ∈ K) {y : Y}
    (hn : orbitClip O b v y ≠ 0) : y ∈ O ∧ y ∈ K := by
  have hy : y ∈ O := by
    by_contra hh
    exact hn (indicator_of_notMem hh _)
  refine ⟨hy,?_⟩
  by_contra hk
  have h (s : ℝ) : v (b y s) = 0 := by
    by_contra hne
    obtain ⟨hu,hw⟩ := hv _ hne
    have := hw (-s)
    rw [hs y hy s hu,neg_add_cancel,h₀ y hy] at this
    exact hk this
  apply hn
  rw [orbitClip,indicator_of_mem hy]
  apply clip_zero
  simp [timeMean,Function.comp_def,h]

theorem orbitClip_regular {Y : Type} [TopologicalSpace Y] (t : Fin n) (p : Y → N₀)
    {O : Set Y} (ho : IsOpen O) (b : Y → ℝ → Y)
    (hm : ∀ y ∈ O, ∀ s, ContinuousAt (uncurry b) (y, s) ∧
      (∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) s m) = p (b y s)) ∧
      (b y s ∈ O → ∀ a, b (b y s) a = b y (a + s)))
    {v : Y → ℂ} (hv : ∀ y ∈ O, ContinuousAt v y ∧ MovingRegular hr t p v y)
    (y : Y) (h : ∃ k : ℕ, 0 < k ∧ ∀ᶠ z in 𝓝 y,
      z ∈ O ∧ Periodic (b z) (k : ℝ) ∧ ∀ s, b z s ∈ O) :
    ContinuousAt (orbitClip O b v) y ∧
    RegularRead hr p (fun z => (orbitClip O b v z : ℂ)) y ∧
    (∀ s, orbitClip O b v (b y s) = orbitClip O b v y) ∧
    ((∀ s, v (b y s) = 1) → orbitClip O b v y = 1) := by
  obtain ⟨k,hk,hp⟩ := h
  obtain ⟨hy,ht,hs⟩ := hp.self_of_nhds
  have he (z) (hz : z ∈ O) : orbitClip O b v z = clip (timeMean (v ∘ b z)) :=
    indicator_of_mem hz _
  have hc : Continuous (v ∘ b y) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (hv _ (hs s)).1.comp ((hm _ hy s).1.comp (f := fun a : ℝ => (y,a)) (by fun_prop))
  have ha : Periodic (v ∘ b y) (k : ℝ) := fun a => congrArg v (ht a)
  have hr' : RegularRead hr p (fun z => (clip (timeMean (v ∘ b z)) : ℂ)) y := by
    refine clipped_read hr t p hk ?_
    filter_upwards [hp] with z hz
    exact ⟨hz.2.1,fun s => ⟨(hm z hz.1 s).1,(hv _ (hz.2.2 s)).1,
      (hv _ (hz.2.2 s)).2,(hm z hz.1 s).2.1⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine (clipped_continuous v b hk ?_).congr_of_eventuallyEq ((ho.eventually_mem hy).mono he)
    filter_upwards [hp] with z hz
    exact ⟨hz.2.1,fun s => (hv _ (hz.2.2 s)).1.comp (f := uncurry b) (hm z hz.1 s).1⟩
  · intro E _ _ _ x u hu hct m h' e
    apply (hr' u hu hct m h' e).congr_of_eventuallyEq
    exact (hct.eventually (ho.eventually_mem (hu.symm ▸ hy))).mono
      fun z hz => congrArg Complex.ofReal (he _ hz)
  · intro t
    have ht' : v ∘ b (b y t) = fun s => (v ∘ b y) (s+t) :=
      funext fun s => congrArg v ((hm y hy t).2.2 (hs t) s)
    rw [he _ (hs t),he _ hy,ht',timeMean_shift hc hk ha]
  intro h'
  rw [he _ hy]
  exact clip_one (timeMean_dist hc hk ha (fun s => by simp [h']))

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
