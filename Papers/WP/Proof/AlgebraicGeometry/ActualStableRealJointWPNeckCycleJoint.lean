import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleActive

/-! Continuity of the reflected orbit for arbitrary initial markings. -/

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


set_option maxHeartbeats 800000 in
-- Compare smooth local charts in the marked space with arbitrary chosen representatives.
theorem turn_joint (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ)
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (p : X₀ → (Q).Orbits) (hp : Continuous p)
    (hq : ∀ x y : X₀, π₀ x = π₀ y → p x = p y)
    {Z : Type} [TopologicalSpace Z] (y : Z → V) (hy : Continuous y)
    (hu : ∀ z, y z ∈ U₀) (m : Z → Raw)
    (hm : ∀ z, ∃ _ : Smooth (Y₁ (y z)).prestable.projection, UniformizedBy h₁ (Y₁ (y z)) (m z))
    (ha : ∀ z, pairMoment 0 t.succ (toModuli (τ (m z))) < turnRadius ^ 2 / 2) :
    Continuous (fun w : Z × ℝ => p (pairTurn h₁ 0 t.succ w.2 (toMarkedClass (τ (m w.1))))) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨z,a⟩
  have hz : (R₀).symm (y z) ∈ smoothOpen h₁ i := by
    constructor
    · rw [(R₀).apply_symm_apply]
      exact ((Drop.select hr).choose i).inside (hu z)
    rw [(R₀).apply_symm_apply]
    exact (hm z).choose
  obtain ⟨f,hf,hr'⟩ := smooth_read h₁ i hz
  let u : Z × ℝ → V := fun w => y w.1
  let r := fun w => f ((R₀).symm (u w))
  have hc : ContinuousAt r (z,a) :=
    hf.comp (f := fun w => (R₀).symm (u w))
      ((R₀).symm.continuous.comp (hy.comp continuous_fst)).continuousAt
  have h' : ∀ᶠ w in 𝓝 (z,a), toModuli (τ (r w)) = toModuli (τ (m w.1)) := by
    have hct : ContinuousAt (fun w => (R₀).symm (u w)) (z,a) :=
      ((R₀).symm.continuous.comp (hy.comp continuous_fst)).continuousAt
    filter_upwards [hct.eventually hr'] with w hw
    change ∃ _ : Smooth
        (Y₁ ((R₀) ((R₀).symm (u w)))).prestable.projection,
        UniformizedBy h₁ (Y₁ ((R₀) ((R₀).symm (u w)))) (r w) at hw
    rw [(R₀).apply_symm_apply] at hw
    obtain ⟨_,e⟩ := hw
    exact reflected_point_congr hr s T ht he τ hτ
      (UniformizedBy.unique h₁ _ _ e (hm w.1).choose_spec)
  have h₀ : pairMoment 0 t.succ (π₀ (toMarkedClass (τ (r (z,a))))) < turnRadius ^ 2 / 2 := by
    change pairMoment 0 t.succ (toModuli (τ (r (z,a)))) < _
    rw [h'.self_of_nhds]
    exact ha z
  have hq' : Continuous (toMarkedClass : Raw → X₀) := continuous_quot_mk
  have hr'' : ContinuousAt (fun w => toMarkedClass (τ (r w))) (z,a) :=
    ((continuous_classReflection s τ hτ).comp hq').continuousAt.comp hc
  have htc := (active_joint hr hstable t _ h₀ a).comp
    (f := fun w : Z × ℝ => (toMarkedClass (τ (r w)), w.2))
    (hr''.prodMk_nhds continuous_snd.continuousAt)
  apply (hp.continuousAt.comp htc).congr_of_eventuallyEq
  filter_upwards [h'] with w hw
  exact hq _ _ (active_congr hr hstable t (m := toMarkedClass (τ (m w.1)))
    (m' := toMarkedClass (τ (r w))) hw.symm w.2)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
