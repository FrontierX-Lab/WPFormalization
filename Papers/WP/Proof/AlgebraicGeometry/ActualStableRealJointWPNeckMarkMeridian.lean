import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkInitial

/-! Positive meridians in the forgetful chart induce one full turn. -/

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

open Filling.Developing.Mirror

set_option maxHeartbeats 1100000 in
-- Track both the atlas points and the lifted markings around the same small positive meridian.
theorem section_monodromy (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (u₀ : A (m₀ x) ⟶ C) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) (W : Set V) (hW : W ∈ 𝓝 x) :
    ∃ (γ : Circle → V) (p : Circle → M₀) (J : ℝ → M₀ ≃ₜ M₀) (l : ℍ ≃ₜ ℍ),
      Continuous γ ∧ Continuous p ∧
      (∀ z, γ z ∈ W ∧ Smooth (Y₁ (γ z)).prestable.projection ∧
        ∃ (hw : γ z ∈ U₀) (he : m₀ (γ z) = m₀ x),
          (overPoint hr i hw he u₀).point = (p z).point) ∧
      (let f z := (sectionAt hr t).coord i ((R₀).symm (γ z))
       ∃ hc hn, Surface.Sphere.Monodromy.turn f hc hn = 1) ∧
      Continuous (fun v : ℝ × M₀ => J v.1 v.2) ∧ (∀ x, J 0 x = x) ∧
      (∀ s, J s (p (circleParam 0)) = p (circleParam s)) ∧
      (∀ i s, J s (Surface.marked hr i) = Surface.marked hr i) ∧
      ∃ y : V, γ (circleParam 0) = y ∧
        ∃ (hw : y ∈ U₀) (he : m₀ y = m₀ x),
          let B := overPoint hr i hw he u₀
          B.point = (p (circleParam 0)).point ∧
          ∃ (_ : Smooth B.source.prestable.projection) (u : Raw) (e : UniformizedBy h₁ B.source u),
          (∀ z, forgetPoint hr B (e.choose.symm ((op u) (l z))) =
            J 1 (forgetPoint hr B (e.choose.symm ((op u) z)))) ∧
          ∃ A' : MulAut β, GeometricMarkingChange (P₁) A' ∧
            ∃ v : Raw, toModuli u = toModuli v ∧ (∀ d, v.val.hom d = u.val.hom (A' d)) ∧
              (∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) ∧
              ∀ (s : MulAut β) (T : ℍ ≃ₜ ℍ), IsotopicToIdentity (T.trans vertical) →
                (∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z) →
                (∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i))) →
                ∀ τ : Raw → Raw,
                  (∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) →
                  toMarkedClass (τ v) = pairTurn h₁ 0 t.succ 1 (toMarkedClass (τ u)) := by
  obtain ⟨a,φ,r,hr',ha,ht,hi,hm,h⟩ := mark_disk hr i hx u₀ t hz hs W hW
  obtain ⟨y,hy,he,hS,u,e,w,hc,hn,J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,hl,
      A',hA',v,hv,hv',hle,hf⟩ :=
    mark_initial hr i φ t ht hi hm (fun w hw => (h w hw).2.2.1) a u₀ hstable hx hz
      (h 0 (mem_ball_self one_pos)).2.1 ha (fun w hw => (h w hw).2.2.2.2)
  have hbase : φ (w (circleParam 0)) = φ y := congrArg φ hclose
  refine ⟨a ∘ w,φ ∘ w,J,l,?_,?_,?_,?_,hcont,hstart,?_,hfix,a y,congrArg a hclose,hy,he,
    ?_,hS,u,e,hl,A',hA',v,hv,hv',hle,hf⟩
  · exact continuous_iff_continuousAt.mpr fun z =>
      (h _ (hinside z)).2.1.continuousAt.comp hc.continuousAt
  · exact continuous_iff_continuousAt.mpr fun z =>
      (h _ (hinside z)).2.2.1.continuousAt.comp hc.continuousAt
  · intro z
    obtain ⟨hw,he',hp⟩ := (h _ (hinside z)).2.2.2.2
    refine ⟨(h _ (hinside z)).1,?_,hw,he',hp⟩
    apply old_smooth hr (overPoint hr i hw he' u₀)
    intro k h'
    exact hn z (hm _ (hinside z) k (Surface.ext (hp.symm.trans h'))).1
  · have H (f : Circle → ℂ) (h' : ∀ z, f z = w z * r) :
        ∃ hc hn, Surface.Sphere.Monodromy.turn f hc hn = 1 := by
      rw [funext h']
      exact ⟨_,_,(turn_scale hc hn (Complex.ofReal_ne_zero.mpr hr'.ne')).trans hturn⟩
    exact H _ fun z => (h _ (hinside z)).2.2.2.1
  · intro s
    exact (congrArg (J s) hbase).trans (hmove s)
  obtain ⟨hw,he',hp⟩ := (h y (hclose ▸ hinside (circleParam 0))).2.2.2.2
  exact hp.trans (congrArg Surface.point hbase.symm)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
