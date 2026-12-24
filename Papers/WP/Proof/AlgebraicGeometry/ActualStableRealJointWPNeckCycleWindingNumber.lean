import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOpen

/-! The lifted physical twist has logarithmic increment two pi i per full turn. -/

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
local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0

theorem turn_winding (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) :
    ∃ U ∈ 𝓝 x, ∀ (b : ℝ → V) (k : ℝ) (m : X₀), Continuous b → Function.Periodic b k →
      (∀ a, b a ∈ U ∧ ∃ (_ : Smooth (Y₁ (b a)).prestable.projection) (u : Raw),
        UniformizedBy h₁ (Y₁ (b a)) u ∧
        toModuli (τ u) = π₀ (pairTurn h₁ 0 t.succ a m)) →
      ∃ H : ℝ → ℂ, Continuous H ∧
        (∀ a, Complex.exp (H a) = (sectionAt hr t).coord i ((R₀).symm (b a))) ∧
        ∀ a, H (a + k) = H a + (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
  let f : V → ℂ := fun y => (sectionAt hr t).coord i ((R₀).symm y)
  have ef : f = (F).density i t := funext fun y =>
    congrArg ((F).density i t) ((R₀).apply_symm_apply y)
  obtain ⟨p,hp,hc⟩ := cycle_open hr i hstable hx t hz hs s he τ hτ
  rw [← ef] at hc
  have hf : AnalyticAt ℂ f x := ef.symm ▸ (F).analytic_density i t x hx
  have hn : fderiv ℂ f x ≠ 0 := by
    rw [ef]
    have hh : (F).density i t x = 0 := by rw [← ef]; exact hz
    obtain ⟨v,hv⟩ := (F).density_simple hr (atlas hr) (atlas h₁) i hx t hh
    exact fun e => hv (by rw [e]; rfl)
  have hr' := Cycles.local_winding hr hstable t hf hz hn p hc
  have h := hr' (by
    intro W hW
    obtain ⟨γ,r,hγ,hU,hf',_,hu,hm,hm',_⟩ :=
      section_phase hr i hstable hx t hz hs W hW one_pos s T hT ht he τ hτ
    refine ⟨γ,toMarkedClass ∘ τ ∘ r,hγ,fun z => (hU z).1,hf',hm,?_,hm'⟩
    intro a
    obtain ⟨hs',e⟩ := hu a
    exact (hp _ (hU _).2.1 hs' (r a) e).symm)
  obtain ⟨U,hU,h'⟩ := h
  refine ⟨_,inter_mem hU ((Q i).coordinates.isOpen.mem_nhds hx),?_⟩
  intro b k m hb hk hbm
  apply h' b k m hb hk
  intro a
  obtain ⟨hy,hy',u,hu,hm⟩ := hbm a
  refine ⟨hy.1,?_,(hp _ hy.2 hy' u hu).trans hm⟩
  rw [ef]
  exact section_smooth_ne hr i hy.2 t hy'

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
