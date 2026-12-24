import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRelatedModuli

/-! An arbitrary real turn of a shrinking labelled waist preserves the smooth retained limit. -/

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

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Reflection Developing.Mirror
local notation "J₀" => Fin (WP.dimension g (n + 1))
variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (T : ℍ ≃ₜ ℍ) (ht : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    T ((a : PSL2) • z) = (s a : PSL2) • T z)

local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

variable {v : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hv : Tendsto v (l : Filter I) (𝓝 υ))

include he hk ht hu hv in
theorem moduli_of_turn (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (p q : I → Raw)
    (hp : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Avoiding h (u j) (p j) K)
    (hq : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Avoiding h (v j) (q j) K)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in L, pairMoment 0 t.succ (toModuli (κ (p j))) < ε)
    (ha : ∀ᶠ j in L, ∃ a : ℝ, toModuli (κ (q j)) =
      forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ a (toMarkedClass (κ (p j))))) :
    toModuli τ = toModuli υ := by
  apply related_moduli h l hu hv t
  intro K hK
  obtain ⟨r, hr, hR⟩ := readSet_exhausts hK
  obtain ⟨M, hM, hh⟩ := readSet_compact hr
  obtain ⟨d, hd, hd'⟩ := moving_gap h l hu hM
  obtain ⟨b, hb, hb'⟩ := moving_gap h l hv hM
  let δ := min d b
  have hδ : 0 < δ := lt_min hd hb
  have hc : 0 < min (δ ^ 2 / 2) (turnRadius ^ 2 / 2) := by
    have := turnRadius_pos
    positivity
  filter_upwards [hp M hM, hq M hM, hm _ hc, ha, hd', hb'] with j hj hk' h1 h2 h3 h4
  obtain ⟨a, ha'⟩ := h2
  refine related_of_turn h s he κ hk T ht hs t _ _ _ _ hr hR hδ ?_ ?_ ?_ ?_ h1 a ha'
  · obtain ⟨Y, hY, N, hN, e, f, hf⟩ := hj
    exact ⟨Y, hY, N, hN, e, f, fun z hz => hf z (hh hz)⟩
  · obtain ⟨Y, hY, N, hN, e, f, hf⟩ := hk'
    exact ⟨Y, hY, N, hN, e, f, fun z hz => hf z (hh hz)⟩
  · exact fun z hz w hw => (min_le_left _ _).trans (h3 z (hh hz) w hw)
  · exact fun z hz w hw => (min_le_right _ _).trans (h4 z (hh hz) w hw)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
