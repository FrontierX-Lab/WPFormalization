import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipOrbit

/-! A regular time-averaged weight supported inside a prescribed neighbourhood. -/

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


set_option maxHeartbeats 650000 in
-- The extension by zero uses the support orbit both forwards and backwards.
theorem invariant_weight (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [NormalSpace Y]
    (t : Fin n) (p : Y → N₀) (b : Y → ℝ → Y) {x : Y}
    {L G O : Set Y} (hG : IsOpen G) (ho : IsOpen O) (hsub : O ⊆ G ∩ L)
    (hp : ∀ y ∈ O, ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2)
    (hi : ∀ y ∈ O, ∃ W ∈ 𝓝 y, InjOn p W)
    (hm : ∀ y ∈ O, ∀ s, ContinuousAt (uncurry b) (y, s) ∧
      ∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) s m) = p (b y s))
    (hb : ∀ y ∈ G ∩ L, b y 0 = y ∧
      ∀ s, b y s ∈ G ∧ (b y s ∈ L → ∀ a, b (b y s) a = b y (a + s)))
    (ht : ∀ D ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, y ∈ G →
      ∃ k : ℕ, 0 < k ∧ ∀ᶠ z in 𝓝 y, z ∈ O ∧ Periodic (b z) (k : ℝ) ∧
        ∀ s, b z s ∈ O ∩ D)
    (U : Set Y) (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∃ w : Y → ℝ, (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ W, w y = 1) ∧ (∀ y ∉ U, w y = 0) ∧
      (∀ y ∈ G, ContinuousAt w y ∧ RegularRead hr p (fun z => (w z : ℂ)) y) ∧
      ∀ y ∈ G ∩ L, ∀ a, w (b y a) = w y := by
  classical
  obtain ⟨K,⟨hk,hK⟩,hk'⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hU (ht U hU))
  let D := {y | y ∈ G → ∀ s, b y s ∈ K}
  have hD : D ∈ 𝓝 x := by
    filter_upwards [ht K hk] with y hy h
    obtain ⟨_,_,h'⟩ := hy h
    exact fun s => (h'.self_of_nhds.2.2 s).2
  obtain ⟨v,hv,he,hv'⟩ := clip_approximation hr hstable t p ho hp hi hD
  let c := orbitClip O b v
  have hc (y) (hy : c y ≠ 0) : y ∈ O ∧ y ∈ K := by
    refine orbitClip_zero (fun z hz => (hb _ (hsub hz)).1)
      (fun z hz s hs => ((hb _ (hsub hz)).2 s).2 (hsub hs).2) ?_ hy
    intro z hz
    exact ⟨(he z hz).2,(he z hz).1 (hsub (he z hz).2).1⟩
  have hc' (y) (hy : y ∈ G) (hy' : y ∈ K) :
      ContinuousAt c y ∧ RegularRead hr p (fun z => (c z : ℂ)) y ∧
      (∀ s, c (b y s) = c y) ∧ ((∀ s, v (b y s) = 1) → c y = 1) := by
    obtain ⟨k,h₀,h⟩ := (hk' hy').2 hy
    refine orbitClip_regular hr t p ho b (fun u hu s =>
      ⟨(hm u hu s).1,(hm u hu s).2,fun hs => ((hb _ (hsub hu)).2 s).2 (hsub hs).2⟩)
      hv y ⟨k,h₀,h.mono ?_⟩
    exact fun z hz => ⟨hz.1,hz.2.1,fun s => (hz.2.2 s).1⟩
  let W := {y | y ∈ K ∧ (y ∈ G → c y = 1)}
  have hw : W ∈ 𝓝 x := by
    let T := {y | y ∈ O → v y = 1}
    filter_upwards [hk,ht T hv'] with y hy h
    refine ⟨hy,fun h' => (hc' y h' hy).2.2.2 ?_⟩
    obtain ⟨_,_,h''⟩ := h h'
    exact fun s => (h''.self_of_nhds.2.2 s).2 (h''.self_of_nhds.2.2 s).1
  let w := fun y => if y ∈ G then c y else if y ∈ W then (1 : ℝ) else 0
  have ew (y) (hy : y ∈ G) : w y = c y := by simp [w,hy]
  refine ⟨W,hw,w,?_,?_,?_,?_,?_⟩
  · intro y
    unfold w
    split
    · exact orbitClip_mem _ _ _ _
    split <;> simp
  · intro y hy
    by_cases h : y ∈ G
    · exact (ew y h).trans (hy.2 h)
    simp [w,h,hy]
  · intro y hy
    have h : y ∉ K := fun h => hy (hk' h).1
    have hz : c y = 0 := Classical.byContradiction fun hn => h (hc y hn).2
    have hn : y ∉ W := fun hy' => h hy'.1
    simp [w,hz,hn]
  · intro y hy
    by_cases h : y ∈ K
    · have he' : w =ᶠ[𝓝 y] c := (hG.eventually_mem hy).mono ew
      refine ⟨(hc' y hy h).1.congr_of_eventuallyEq he',?_⟩
      intro E _ _ _ a u hu hu' m hm' h'
      apply ((hc' y hy h).2.1 u hu hu' m hm' h').congr_of_eventuallyEq
      subst y
      exact (hu'.eventually he').mono fun z hz => congrArg Complex.ofReal hz
    have hz : w =ᶠ[𝓝 y] 0 := by
      filter_upwards [hG.eventually_mem hy,hK.isClosed.isOpen_compl.eventually_mem h] with z h' he'
      rw [ew z h']
      exact Classical.byContradiction fun hn => he' (hc z hn).2
    refine ⟨continuousAt_const.congr_of_eventuallyEq hz,?_⟩
    intro E _ _ _ a u hu hu' _ _ _
    subst y
    exact (contDiffAt_const (c := ((0 : ℝ) : ℂ))).congr_of_eventuallyEq
      ((hu'.eventually hz).mono fun z he' => congrArg Complex.ofReal he')
  intro y hy a
  obtain ⟨hg,hg'⟩ := (hb _ hy).2 a
  rw [ew _ hg,ew _ hy.1]
  by_cases h : c y = 0
  · rw [h]
    by_contra h'
    have ht' := (hc' _ hg (hc _ h').2).2.2.1 (-a)
    rw [hg' (hsub (hc _ h').1).2,neg_add_cancel,(hb _ hy).1,h] at ht'
    exact h' ht'.symm
  exact (hc' y hy.1 (hc _ h).2).2.2.1 a

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
