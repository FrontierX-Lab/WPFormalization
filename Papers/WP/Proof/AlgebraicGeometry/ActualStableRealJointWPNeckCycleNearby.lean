import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePhysical

/-! Physical orbits remain in the chosen neighbourhood of a collision. -/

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


set_option maxHeartbeats 1000000 in
-- Work over the chosen finite chart while the smooth locus is read in the full atlas.
theorem nearby_orbits (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (U : Set V) (hU : U ∈ 𝓝 x)
    (W : Set (Q).Orbits) (hW : W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩)) :
    ∃ O : Set V, IsOpen O ∧ (∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O) ∧
    ∃ (M : O → X₀) (α : O → ℝ → (Q).Orbits), Continuous (uncurry α) ∧
      (∀ z, Periodic (α z) 1) ∧
      (∀ z, z.val ∈ U ∧ ∃ hu, (Q).orbit ⟨i,z.val,hu⟩ = α z 0) ∧
      (∀ z a, α z a ∈ W ∧ ∃ r : Raw, toMarkedClass (τ r) =
        pairTurn h₁ 0 t.succ a (M z) ∧ α z a = rawPoint hr r) ∧
      ∀ z z' a, α z a = α z' 0 → ∀ d, α z' d = α z (d+a) := by
  have hd : 0 < turnRadius ^ 2 / 2 := by
    have := turnRadius_pos
    positivity
  have h := ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU).and
    ((Q i).coordinates.isOpen.eventually_mem hx)).and
    ((small_moment hr i s he τ hτ hstable hx t hz _ hd).and
      (turn_near hr i hstable hx t hz hs W hW s T hT ht he τ hτ))
  obtain ⟨L,hL,ho,hx'⟩ := _root_.mem_nhds_iff.mp h
  let O := L ∩ (R₀).symm ⁻¹' smoothOpen h₁ i
  have hu (z : O) : z.val ∈ U₀ := (hL z.property.1).1.2
  have hy (z : O) : Smooth (Y₁(z.val)).prestable.projection := by
    have hw := (show (R₀).symm z.val ∈ smoothOpen h₁ i from z.property.2).2
    rw [(R₀).apply_symm_apply] at hw
    exact hw
  have hw : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O := by
    filter_upwards [ho.mem_nhds hx'] with y h₁' h₂
    refine ⟨h₁',?_⟩
    change (R₀).symm y ∈ smoothOpen h₁ i
    constructor
    · rw [(R₀).apply_symm_apply]
      exact ((Drop.select hr).choose i).inside (hL h₁').1.2
    rw [(R₀).apply_symm_apply]
    exact h₂
  have hm' (z : O) : ∃ m : Raw, @UniformizedBy _ _ h₁ (Y₁(z.val)) (hy z) m := by
    let _ := hy z
    exact uniformizes h₁ _
  choose m hm using hm'
  obtain ⟨α,hc,hp,hα,hq,hg⟩ :=
    physical_orbit hr i hstable t s T hT ht he τ hτ Subtype.val continuous_subtype_val
      hu m (fun z => ⟨hy z,hm z⟩) (fun z => (hL z.property.1).2.1 (hy z) _ (hm z))
  refine ⟨O,ho.inter ((smooth_open h₁ i).preimage (R₀).symm.continuous),
    hw,fun z => toMarkedClass (τ (m z)),α,hc,hp,
    fun z => ⟨(hL z.property.1).1.1,hu z,hα z⟩,?_,hg⟩
  intro z a
  refine ⟨?_,hq z a⟩
  obtain ⟨r,hr',hr''⟩ := hq z a
  rw [hr'']
  let o := (raw_orbit hr r).choose
  obtain ⟨h₀,e⟩ := (raw_orbit hr r).choose_spec
  exact (hL z.property.1).2.2 (hu z) (hy z) (m z) (hm z) a o.1 o.2.val
    o.2.property h₀ r e (congrArg (π₀) hr')

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
