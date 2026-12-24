import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortCycles
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleWindingNumber
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReflectedOrbit

/-! Triviality of automorphisms over the punctured neighbourhood of a collision. -/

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


set_option maxHeartbeats 1200000 in
-- The projection and the marked lift run over two dependent presentations of the same family.
theorem lifted_turn (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 ((Q).orbit ⟨i,x,hx⟩), ∀ m : X₀,
      (∀ (a : ℝ) (j : Index (families h₁)) (z : V)
        (hj : z ∈ (Q j).coordinates.domain)
        (_ : Smooth ((domains h₁).curve j z).prestable.projection)
        (u : Raw) (_ : UniformizedBy h₁ ((domains h₁).curve j z) u),
        toModuli (τ u) = π₀ (pairTurn h₁ 0 t.succ a m) → (Q).orbit ⟨j,z,hj⟩ ∈ W) →
      ∃ (k : ℕ) (b : ℝ → V) (H : ℝ → ℂ),
        0 < k ∧ Continuous b ∧ Function.Periodic b (k : ℝ) ∧
        (∀ a, b a ∈ U ∧ b a ∈ U₀ ∧ ∃ (_ : Smooth (Y₁ (b a)).prestable.projection) (u : Raw),
          UniformizedBy h₁ (Y₁ (b a)) u ∧
          toModuli (τ u) = π₀ (pairTurn h₁ 0 t.succ a m)) ∧
        Continuous H ∧ (∀ a, Complex.exp (H a) = (sectionAt hr t).coord i ((R₀).symm (b a))) ∧
        ∀ a, H (a + k) = H a + (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
  obtain ⟨B,hB,hw⟩ := turn_winding hr i hstable hx t hz hs s T hT ht he τ hτ
  obtain ⟨W,hW,hc⟩ := collision_cycles hr i hx t hz (U ∩ B) (inter_mem hU hB)
  obtain ⟨p,hp,hrp,hq⟩ := reflected_orbit hr s he τ hτ T ht hT
  refine ⟨W,hW,?_⟩
  intro m hm
  let M := fun a => pairTurn h₁ 0 t.succ a m
  let α := p ∘ M
  have hp' : Function.Periodic α 1 := by
    intro a
    obtain ⟨r,hr',hr''⟩ := hrp (M a)
    refine (hq _ r ?_).trans hr''.symm
    change π₀ (toMarkedClass (τ r)) = _
    rw [hr']
    exact (pairTurn_periodic h₁ hstable (Fin.succ_ne_zero t).symm m a).symm
  obtain ⟨k,b,hk,hb,hper,hb'⟩ := hc α (hp.comp (turn_path hr hstable t m)) hp' (by
    intro a
    obtain ⟨r,hr',hr''⟩ := hrp (M a)
    change p (M a) ∈ W ∧ _
    rw [hr'']
    let o := (raw_orbit hr r).choose
    obtain ⟨hy,hu⟩ := (raw_orbit hr r).choose_spec
    exact ⟨hm a o.1 o.2.val o.2.property hy r hu (congrArg (π₀) hr'),
      o.1,o.2.val,o.2.property,hy,hr''.symm⟩)
  have hb'' (a : ℝ) : b a ∈ (U ∩ B) ∧ b a ∈ U₀ ∧
      ∃ (_ : Smooth (Y₁ (b a)).prestable.projection) (u : Raw),
        UniformizedBy h₁ (Y₁ (b a)) u ∧ toModuli (τ u) = π₀ (M a) := by
    obtain ⟨hu,hy,ha,_⟩ := hb' a
    obtain ⟨r,hr',hr''⟩ := hrp (M a)
    obtain ⟨hs',e⟩ := rawPoint_lift hr i hy (hr''.symm.trans ha.symm)
    exact ⟨hu,hy,hs',r,e,congrArg (π₀) hr'⟩
  obtain ⟨H,hH⟩ := hw b k m hb hper (fun a => ⟨(hb'' a).1.2,(hb'' a).2.2⟩)
  exact ⟨k,b,H,hk,hb,hper,fun a => ⟨(hb'' a).1.1,(hb'' a).2⟩,hH⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
