import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckAnchoredDisk

/-! Equivariant holomorphic disks transfer the actual retained deck words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0


variable {C' : StableMarkedCurveFamily k₀ g n} [Smooth C'.prestable.projection]
    (L : Lift h C') [Smooth L.source.prestable.projection]
    {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (v : UniformizedBy (stable_succ h) L.source σ)


variable {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (u : UniformizedBy h C' υ)

variable (J : Surface h C ≃ₜ Surface h C') (R S : ℍ ≃ₜ ℍ)
    (he : ∀ z, J (forgetPoint h B (oldChart (stable_succ h) e z)) =
      forgetPoint h L (oldChart (stable_succ h) v (R z)))
    (hs : ∀ z, oldChart h u (S z) = J (oldChart h f z))

variable (hR : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    R (ρ.val.hom a • z) = σ.val.hom a • R z)
    (ψ : Deck (actualWPReference g n h).val ≃* Deck (actualWPReference g n h).val)
    (hS : ∀ a z, S (τ.val.hom a • z) = υ.val.hom (ψ a) • S z)

def Transfers (τ υ : BorderedWP.MarkedRepresentation P₀ 0) (ψ : γ ≃* γ) (K : Set ℍ) : Prop :=
  ∃ (r : ℝ) (U : ℍ → ℍ), r ∈ Ioo 0 1 ∧ K ⊆ readSet r ∧
    (∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ U z) ∧
    ∀ a : γ, ∀ z ∈ readSet r, τ.val.hom a • z ∈ readSet r →
      U (τ.val.hom a • z) = υ.val.hom (ψ a) • U z

include he hs hR hS in
theorem transfers_of_alignment {r : ℝ} (hr : r ∈ Ioo 0 1) {W V : ℍ → ℍ}
    (hd : CoupledDisk h B e f r σ W V) {K : Set ℍ} (hk : K ⊆ readSet r) :
    Transfers h τ υ ψ K := by
  obtain ⟨G, hg, hp, ha⟩ := anchored_disk h B e f L v u J R S he hs hr hd
  refine ⟨r, G ∘ V, hr, hk, fun z hz => (hg _).comp z (hd.1 z hz).2.1, ?_⟩
  intro a z hz hy
  let y := τ.val.hom a • z
  have hw : oldChart h₁ e (W z) = oldChart h₁ e (W y) := by
    rw [(hd.1 z hz).2.2, (hd.1 y hy).2.2, oldChart_deck]
  obtain ⟨d, hd'⟩ := oldChart_word e hw
  obtain ⟨c, hc⟩ := Deletion.deck_action h L v u G hg.continuous
    (fun x => congrArg Surface.point (hp x)) d
  obtain ⟨b, rfl⟩ := (lift υ).surjective c
  have hgb (x : ℍ) : G (σ.val.hom d • x) = υ.val.hom b • G x := by rw [hc, lift_smul]
  have heq : b = ψ a := by
    apply returns_unique h (τ := υ) (S z)
    rw [← hS, ← ha y hy, ← hd', hR, hgb, ha z hz]
  change G (V y) = _
  rw [← hd.2 z hz y hy d hd', hgb, heq]
  rfl


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
