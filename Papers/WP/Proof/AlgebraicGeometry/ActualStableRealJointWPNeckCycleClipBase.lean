import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleClipContinuous

/-! A physical cutoff with prescribed inner and outer support. -/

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


theorem clip_approximation (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [NormalSpace Y] (t : Fin n) (p : Y → N₀) {O : Set Y} (ho : IsOpen O)
    (hp : ∀ y ∈ O, ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2)
    (hi : ∀ y ∈ O, ∃ W ∈ 𝓝 y, InjOn p W) {x : Y} {D : Set Y} (hd : D ∈ 𝓝 x) :
    ∃ v : Y → ℂ, (∀ y ∈ O, ContinuousAt v y ∧ MovingRegular hr t p v y) ∧
      (∀ y, v y ≠ 0 → y ∈ D ∩ O) ∧ ∀ᶠ y in 𝓝 x, y ∈ O → v y = 1 := by
  classical
  obtain ⟨f,h₀,hOne,_⟩ :=
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
      isClosed_singleton (Set.disjoint_singleton_right.mpr
        (show x ∉ (interior D)ᶜ by simpa only [notMem_compl_iff] using
          mem_interior_iff_mem_nhds.mpr hd))
  have hx : f x = 1 := hOne (mem_singleton x)
  let L := fun y => Complex.ofReal (f y)
  have hL : Continuous L := Complex.continuous_ofReal.comp f.continuous
  obtain ⟨g,hg⟩ := moving_approximation hr hstable t p ho hp hi L
    (fun _ _ => hL.continuousAt) (1/8) (by norm_num)
  let v : Y → ℂ := O.indicator (fun y => (clip (g y) : ℂ))
  have he (y) (hy : y ∈ O) : v y = clip (g y) := indicator_of_mem hy _
  refine ⟨v,?_,?_,?_⟩
  · intro y hy
    obtain ⟨h,_,hm⟩ := hg y hy
    refine ⟨?_,?_⟩
    · exact (Complex.continuous_ofReal.continuousAt.comp
        (clip_regular.continuous.continuousAt.comp h)).congr_of_eventuallyEq
          ((ho.eventually_mem hy).mono he)
    intro E _ _ a u hu hc m h' s hs hp'
    have hv := hm u hu hc m h' s hs hp'
    have hw : ContDiffAt ℝ 1 (fun z => (clip (g (u z)) : ℂ)) a :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp a (clip_regular.contDiffAt.comp a hv)
    apply hw.congr_of_eventuallyEq
    exact (hc.eventually (ho.eventually_mem (hu.symm ▸ hy))).mono fun _ h'' => he _ h''
  · intro y hy
    have hyo : y ∈ O := by
      by_contra hh
      exact hy (indicator_of_notMem hh _)
    refine ⟨?_,hyo⟩
    by_contra hh
    have hf' : L y = 0 := by
      have hf₀ : f y = 0 := h₀ (fun h => hh (interior_subset h))
      simp [L,hf₀]
    have h := (hg y hyo).2.1
    rw [hf'] at h
    exact hy (by rw [he y hyo,clip_zero (h.trans (by norm_num)),Complex.ofReal_zero])
  have hw : L x = 1 := by simp [L,hx]
  filter_upwards [hL.continuousAt.eventually (ball_mem_nhds (L x) (by norm_num :
    (0 : ℝ) < 1/8))] with y hy hyo
  rw [he y hyo]
  rw [hw] at hy
  have h := dist_triangle (g y) (L y) (1 : ℂ)
  rw [dist_eq_norm,dist_eq_norm] at h
  rw [clip_one (le_trans h (by linarith [(hg y hyo).2.1])),Complex.ofReal_one]

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
