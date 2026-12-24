import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiNearby

/-! Free lifting of the actual twist near a nodal base. -/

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

set_option maxHeartbeats 1200000 in
-- Pull the actual angular action into the finite source chart and compare both orbit lifts.
theorem lifted_family_nodes (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hnear : TurnsNear hr i hx t τ)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ O : Set V, IsOpen O ∧ (∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection → y ∈ O) ∧
    ∃ (M : O → X₀) (b : O → ℝ → V), Continuous (uncurry b) ∧
      (∀ z, b z 0 = z.val) ∧
      (∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (b y) (k : ℝ)) ∧
      (∀ z a, b z a ∈ U ∧ b z a ∈ U₀ ∧
        ∃ (_ : Smooth (Y₁(b z a)).prestable.projection) (r : Raw),
          UniformizedBy h₁ (Y₁(b z a)) r ∧
          toModuli (τ r) = π₀ (pairTurn h₁ 0 t.succ a (M z))) ∧
      ∀ z z' a, b z a = z'.val → ∀ d, b z' d = b z (d+a) := by
  obtain ⟨L,hL,W,hW,hc⟩ :=
    collision_family hr i hx t hz (U ∩ _) (inter_mem hU (collision_free hr i hx t hz))
  obtain ⟨O,ho,hn,M,α,ha,hp,he',hrp,hg⟩ :=
    nearby_orbits_nodes hr i hstable hx t hz s T hT ht he τ hτ hnear L hL W hW
  obtain ⟨b,hb,h₀,hper,hb'⟩ := hc Subtype.val α continuous_subtype_val ha hp he' (by
    intro z a
    obtain ⟨hw,r,_,hr''⟩ := hrp z a
    let o := (raw_orbit hr r).choose
    obtain ⟨hy,_⟩ := (raw_orbit hr r).choose_spec
    exact ⟨hw,o.1,o.2.val,o.2.property,hy,hr''.symm⟩)
  refine ⟨O,ho,hn,M,b,hb,h₀,hper,?_,?_⟩
  · intro z a
    obtain ⟨hu,hy,ha',_⟩ := hb' z a
    obtain ⟨_,r,hr',hr''⟩ := hrp z a
    obtain ⟨hs',e⟩ := rawPoint_lift hr i hy (hr''.symm.trans ha'.symm)
    exact ⟨hu.1,hy,hs',r,e,congrArg (π₀) hr'⟩
  intro z z' a heq
  have heq' : α z a = α z' 0 := by
    obtain ⟨_,hy,ha',_⟩ := hb' z a
    obtain ⟨_,hy',ha''⟩ := he' z'
    rw [← ha',← ha'']
    exact congrArg (Q).orbit (congrArg (Sigma.mk i) (Subtype.ext heq))
  have hf (w : O) : Continuous (b w) := hb.comp (continuous_const.prodMk continuous_id)
  apply congrFun
  refine free_lift_unique hr i (b z') (fun d => b z (d+a)) (hf z')
    ((hf z).comp (continuous_id.add continuous_const)) ?_ (by simp [h₀,heq])
  intro d
  obtain ⟨hu,hy,ha',hy'⟩ := hb' z' d
  obtain ⟨_,hw,hd,_⟩ := hb' z (d+a)
  exact ⟨hy,hw,ha'.trans ((hg z z' a heq' d).trans hd.symm),hu.2 hy'⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
