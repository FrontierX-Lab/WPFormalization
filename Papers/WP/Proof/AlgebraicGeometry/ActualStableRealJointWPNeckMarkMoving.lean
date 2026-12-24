import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPath

/-! A continuous FN lifting of one positive turn of a retained marked point. -/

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
local notation "T₁" => Fin (WP.dimension g (n + 1))

open Developing WP.V5.Spectral.ActualCuspCountProof
local notation "Ref" => CompleteSurface (Subtype.val (R₁))
local notation "pr₀" => referenceProjection (R₁)
local notation "κ" j:max => referenceCentre (P₁) j

variable (φ : ℂ → Surface hr C) (t : Fin n) (ht : φ 0 = Surface.marked hr t)
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (hm : ∀ w ∈ ball (0 : ℂ) 1, ∀ j, φ w = Surface.marked hr j → w = 0 ∧ j = t)
    (hφ : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w)

open Filling.Developing.Mirror
variable (a : ℂ → Model (WP.dimension g (n + 1)))
    (u₀ : (domains hr).curve ((forget hr).onIndex i) ((forget hr).onChart i x) ⟶ C)

include ht hi hm hφ
set_option maxHeartbeats 1050000 in
-- Choose an actual frame, develop the positive meridian and identify both endpoint markings.
theorem moving_orbit (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (ha : AnalyticAt ℂ a 0) (h₀ : a 0 = x)
    (hp : ∀ w ∈ D₀, ∃ (hw : a w ∈ U₀) (he : m₀ (a w) = m₀ x),
      (overPoint hr i hw he u₀).point = (φ w).point) :
    ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (r : ℝ → Raw),
      (∀ z, w z ∈ D₀) ∧ Surface.Sphere.Monodromy.turn w hc hn = 1 ∧
      Continuous (BorderedWP.toMarkedClass ∘ r) ∧
      (∀ a, ∃ H : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (r a)),
        H (φ (w (circleParam a))) = markedCentre (r a) 0 ∧
        ∀ k : Fin n, H (Surface.marked hr k) = markedCentre (r a) k.succ) ∧
      ∀ (s : MulAut β) (T : ℍ ≃ₜ ℍ), IsotopicToIdentity (T.trans vertical) →
        (∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z) →
        (∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i))) →
        ∀ τ : Raw → Raw, (∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) →
          toMarkedClass (τ (r 1)) = pairTurn h₁ 0 t.succ 1 (toMarkedClass (τ (r 0))) := by
  obtain ⟨ε,hε,H⟩ := mark_orbit hr φ t ht hi hm hφ
  have hh := mark_active hr i hstable hx t hz hε
  rw [← h₀] at hh
  have hnear := ha.continuousAt.eventually hh
  obtain ⟨y,⟨hy,h⟩,hn⟩ := ((hnear.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D₀ from
    ball_mem_nhds _ one_pos)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ≠ 0)).exists
  obtain ⟨hw,he,hB⟩ := hp y h
  let B := overPoint hr i hw he u₀
  have hne (j : Fin n) : B.point ≠ C.prestable.marks j := by
    intro h'
    exact hn (hm y h j (Surface.ext (hB.symm.trans h'))).1
  let _inst := old_smooth hr B hne
  obtain ⟨u,e,E,L,hE,hEz,hEt,hL',K,hK,hK'⟩ := begin_track hr B (z := φ y) hB
  obtain ⟨D,j,⟨T⟩,hb,hc,hL⟩ := hy _inst u e
  obtain ⟨w,hw',hn',J,l,_,hinside,hturn,hcont,hstart,hmove,hfix,hl,
      A',_,v,_,hv',hle,hf⟩ := H y h hn B hB u e D j hb hL
  obtain ⟨r,hc',h₁',h₂',h₃'⟩ := marked_path hr φ t hi hm hφ u v E L hE hEz hEt hL'
    K hK' w hw' hn' J l hinside hcont hstart hmove hfix
    (fun z => by rw [hK,hK]; exact hl z) A' hv' hle
  refine ⟨w,hw',hn',r,hinside,hturn,hc',h₃',?_⟩
  intro s T' hT ht' hs τ hτ
  change classReflection s τ hτ (toMarkedClass (r 1)) =
    pairTurn h₁ 0 t.succ 1 (classReflection s τ hτ (toMarkedClass (r 0)))
  rw [h₁',h₂']
  exact mark_period hr hstable t D j T hb u v hc (hf T) s T' hT ht' hs τ hτ

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
