import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkMoving

/-! A continuous lift of the actual section meridian in an arbitrary neighbourhood. -/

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

open Filling.Developing.Mirror

theorem section_lift (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) (W : Set V) (hW : W ∈ 𝓝 x) :
    ∃ (γ : Circle → V) (r : ℝ → Raw), Continuous γ ∧
      (∀ z, γ z ∈ W ∧ γ z ∈ U₀ ∧ m₀ (γ z) = m₀ x) ∧
      (let f z := (sectionAt hr t).coord i ((R₀).symm (γ z))
       ∃ hc hn, Surface.Sphere.Monodromy.turn f hc hn = 1) ∧
      Continuous (BorderedWP.toMarkedClass ∘ r) ∧
      (∀ a, ∃ _ : Smooth (Y₁ (γ (circleParam a))).prestable.projection,
        UniformizedBy h₁ (Y₁ (γ (circleParam a))) (r a)) ∧
      ∀ (s : MulAut β) (T : ℍ ≃ₜ ℍ), IsotopicToIdentity (T.trans vertical) →
        (∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z) →
        (∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i))) →
        ∀ τ : Raw → Raw, (∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) →
          toMarkedClass (τ (r 1)) = pairTurn h₁ 0 t.succ 1 (toMarkedClass (τ (r 0))) := by
  let _ := hs
  let u := 𝟙 (A (m₀ x))
  obtain ⟨a,φ,c,hc,ha,ht,hi,hm,h⟩ := mark_disk hr i hx u t hz hs W hW
  obtain ⟨w,hw,hn,r,hinside,hturn,hc',hK,hf⟩ :=
    moving_orbit hr i φ t ht hi hm (fun w hw => (h w hw).2.2.1) a u hstable hx hz
      (h 0 (mem_ball_self one_pos)).2.1 ha (fun w hw => (h w hw).2.2.2.2)
  refine ⟨a ∘ w,r,?_,?_,?_,hc',?_,hf⟩
  · exact continuous_iff_continuousAt.mpr fun z =>
      (h _ (hinside z)).2.1.continuousAt.comp hw.continuousAt
  · intro z
    obtain ⟨hu,he,_⟩ := (h _ (hinside z)).2.2.2.2
    exact ⟨(h _ (hinside z)).1,hu,he⟩
  · have H (f : Circle → ℂ) (h' : ∀ z, f z = w z * c) :
        ∃ hc hn, Surface.Sphere.Monodromy.turn f hc hn = 1 := by
      rw [funext h']
      exact ⟨_,_,(turn_scale hw hn (Complex.ofReal_ne_zero.mpr hc.ne')).trans hturn⟩
    exact H _ fun z => (h _ (hinside z)).2.2.2.1
  intro z
  obtain ⟨hu,he,hp⟩ := (h _ (hinside (circleParam z))).2.2.2.2
  let B := overPoint hr i hu he u
  have hne (j : Fin n) : B.point ≠ (A (m₀ x)).prestable.marks j := by
    intro h'
    exact hn _ (hm _ (hinside (circleParam z)) j (Surface.ext (hp.symm.trans h'))).1
  let h₁' := old_smooth hr B hne
  obtain ⟨T,_,hT,hT'⟩ := old_equiv hr B
  obtain ⟨K,hK₀,hK'⟩ := hK z
  refine ⟨h₁',T.trans K,?_⟩
  intro j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k,rfl⟩
  · exact (congrArg K (Surface.ext (hT'.trans hp))).trans hK₀
  exact (congrArg K (hT k)).trans (hK' k)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
