import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnConnected

/-! One marked frame reads the phase increase on the complete section meridian. -/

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

theorem section_phase (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) (W : Set V) (hW : W ∈ 𝓝 x)
    {ε : ℝ} (hε : 0 < ε)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) :
    ∃ (γ : Circle → V) (r : ℝ → Raw), Continuous γ ∧
      (∀ z, γ z ∈ W ∧ γ z ∈ U₀ ∧ m₀ (γ z) = m₀ x) ∧
      (let f z := (sectionAt hr t).coord i ((R₀).symm (γ z))
       ∃ hc hn, Surface.Sphere.Monodromy.turn f hc hn = 1) ∧
      Continuous (BorderedWP.toMarkedClass ∘ r) ∧
      (∀ a, ∃ _ : Smooth (Y₁ (γ (circleParam a))).prestable.projection,
        UniformizedBy h₁ (Y₁ (γ (circleParam a))) (r a)) ∧
      let m := BorderedWP.toMarkedClass ∘ τ ∘ r
      Continuous m ∧ m 1 = pairTurn h₁ 0 t.succ 1 (m 0) ∧
      (∀ z, Physical.Surgery.Active h₁ 0 t.succ (m z) ∧
        pairMoment 0 t.succ (forgetMarking (P₁) 0 (m z)) < ε ^ 2 / 2) ∧
      ∃ B : Phase h₁ 0 t.succ, Continuous (Physical.Surgery.phase h₁ B ∘ m) ∧
        (∀ z, cuff B.D B.j (m z) < turnRadius) ∧
        Physical.Surgery.phase h₁ B (m 1) = Physical.Surgery.phase h₁ B (m 0) + 1 := by
  have h := mark_active hr i hstable hx t hz hε
  obtain ⟨γ,r,hγ,hU,hf,hc,hu,hv⟩ :=
    section_lift hr i hstable hx t hz hs _ (inter_mem hW h)
  let m := BorderedWP.toMarkedClass ∘ τ ∘ r
  have hc' : Continuous m := (continuous_classReflection s τ hτ).comp hc
  have h₁' := hv s T hT ht he τ hτ
  have ha (z : ℝ) : Physical.Surgery.Active h₁ 0 t.succ (m z) ∧
      pairMoment 0 t.succ (forgetMarking (P₁) 0 (m z)) < ε ^ 2 / 2 := by
    obtain ⟨hs',hr'⟩ := hu z
    obtain ⟨D,j,⟨N⟩,hb,hb',hl⟩ := (hU (circleParam z)).1.2 hs' _ hr'
    have hm := pair_mirror s he (r z) (τ (r z)) (hτ _) 0 t.succ
    have hh := active_read h₁ hstable N hb _ hb'
    change pairMoment 0 t.succ (toModuli (τ (r z))) < turnRadius ^ 2 / 2 ∧
      pairMoment 0 t.succ (toModuli (τ (r z))) < ε ^ 2 / 2
    rw [hm]
    refine ⟨hh.2,?_⟩
    have hp := phase_positive h₁ (⟨D,N,j,hb,0⟩ : Phase h₁ 0 t.succ) (toMarkedClass (r z)) j
    change 0 < cuff D j (toMarkedClass (r z)) at hp
    change pairMoment 0 t.succ (forgetMarking (P₁) 0 (toMarkedClass (r z))) < ε ^ 2 / 2
    have hk : cuff D j (toMarkedClass (r z)) < ε := by
      rw [← chart_length N,N.actualLength]
      exact hl
    rw [hh.1]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hk hp.le (by decide)) (by norm_num)
  obtain ⟨B,hB,hL,hp⟩ := active_meridian h₁ hstable (Fin.succ_ne_zero t).symm m
    hc'.continuousOn isPreconnected_univ (fun z _ => (ha z).1) (mem_univ (0 : ℝ))
    (b := 1) h₁'
  exact ⟨γ,r,hγ,fun z => ⟨(hU z).1.1,(hU z).2⟩,hf,hc,hu,hc',h₁',ha,B,
    continuousOn_univ.mp hB,fun z => hL z (mem_univ z),hp⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
