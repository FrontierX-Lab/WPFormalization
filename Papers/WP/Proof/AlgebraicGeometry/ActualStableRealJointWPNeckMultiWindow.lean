import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiWindingFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleWindow

/-! Free physical windows near arbitrary collisions. -/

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

set_option maxHeartbeats 1100000 in
-- The finite cover and full atlas present the same smooth curves.
theorem active_window_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (L : Set V) (hL : L ∈ 𝓝 x) :
    ∃ (p : V → N₀) (O : Set V), IsOpen O ∧
      (∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O) ∧
      (∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
        (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r)) ∧
      (∀ y ∈ O, y ∈ L ∧ y ∈ U₀ ∧ Smooth (Y₁ y).prestable.projection ∧
        Subsingleton ((Q).curve i y ⟶ (Q).curve i y)) ∧
      (∀ y ∈ O, ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2) ∧
      (∀ y ∈ O, ∃ W ∈ 𝓝 y, InjOn p W) := by
  obtain ⟨z,hz'⟩ := (smooth_frequent h₁ i (((Drop.select hr).choose i).inside hx)).exists
  let _ := hz'
  obtain ⟨r₀,_⟩ := uniformizes h₁ (Y₁ z)
  obtain ⟨p,hp'⟩ := cycle_projection hr i r₀ s he τ hτ
  have hp := fun y hy hsm => (hp' y hy hsm).2
  have hd : 0 < turnRadius ^ 2 / 2 := by
    have := turnRadius_pos
    positivity
  have ha : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection →
      ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2 := by
    filter_upwards [(Q i).coordinates.isOpen.eventually_mem hx,
      small_moment hr i s he τ hτ hstable hx t hz _ hd] with y hy hm hsm
    refine ⟨(hp' y hy hsm).1,?_⟩
    obtain ⟨r,e⟩ := uniformizes h₁ (Y₁ y)
    rw [hp y hy hsm r e]
    exact hm hsm r e
  have hv := ((show ∀ᶠ y in 𝓝 x, y ∈ L from hL).and
    ((Q i).coordinates.isOpen.eventually_mem hx)).and ((collision_free hr i hx t hz).and ha)
  obtain ⟨K,hK,ho,hx'⟩ := _root_.mem_nhds_iff.mp hv
  let O := K ∩ (R₀).symm ⁻¹' smoothOpen h₁ i
  have hO : IsOpen O := ho.inter ((smooth_open h₁ i).preimage (R₀).symm.continuous)
  have hu (y) (hy : y ∈ O) : y ∈ L ∧ y ∈ U₀ ∧ Smooth (Y₁ y).prestable.projection ∧
      Subsingleton ((Q).curve i y ⟶ (Q).curve i y) := by
    have hh := (show (R₀).symm y ∈ smoothOpen h₁ i from hy.2).2
    rw [(R₀).apply_symm_apply] at hh
    exact ⟨(hK hy.1).1.1,(hK hy.1).1.2,hh,(hK hy.1).2.1 hh⟩
  refine ⟨p,O,hO,?_,hp,hu,?_,?_⟩
  · filter_upwards [ho.mem_nhds hx'] with y hy h
    refine ⟨hy,?_⟩
    change (R₀).symm y ∈ smoothOpen h₁ i
    constructor
    · rw [(R₀).apply_symm_apply]
      exact ((Drop.select hr).choose i).inside (hK hy).1.2
    rw [(R₀).apply_symm_apply]
    exact h
  · intro y hy
    obtain ⟨_,_,hsm,_⟩ := hu y hy
    exact (hK hy.1).2.2 hsm
  intro y hy
  obtain ⟨_,hy',_,hfree⟩ := hu y hy
  obtain ⟨W,hW,_,hi⟩ := separate_free (arrows hr) hy' hfree
  refine ⟨W ∩ O,inter_mem hW (hO.mem_nhds hy),?_⟩
  intro u hu' v hv' h
  obtain ⟨_,h₁',h₂',_⟩ := hu u hu'.2
  obtain ⟨_,h₃',h₄',_⟩ := hu v hv'.2
  exact hi _ hu'.1 _ hv'.1 (((Q).orbit_eq _ _).mp
    (orbit_of_projection hr i s T hT ht he τ hτ p hp h₁' h₃' h₂' h₄' h))

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
