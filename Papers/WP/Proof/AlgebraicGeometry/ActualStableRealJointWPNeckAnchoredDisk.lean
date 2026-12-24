import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRelativeLifts

/-! Align the holomorphic forgetful lift with the retained marking over a connected disk. -/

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

include he hs in
theorem anchored_disk {r : ℝ} (hr : r ∈ Ioo 0 1) {W V : ℍ → ℍ}
    (hd : CoupledDisk h B e f r σ W V) :
    ∃ G : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ G ∧
      (∀ z, oldChart h u (G z) = forgetPoint h L (oldChart h₁ v z)) ∧
      ∀ z ∈ readSet r, G (R (W z)) = S z := by
  obtain ⟨H, hH, hh⟩ := forget_lift h L v u
  have hp (z : ℍ) : oldChart h u (H z) = forgetPoint h L (oldChart h₁ v z) :=
    Surface.ext (hh z)
  have hq (z : ℍ) (hz : z ∈ readSet r) : oldChart h u (H (R (W z))) = oldChart h u (S z) := by
    rw [hp, ← he, (hd.1 z hz).2.2, forget_restore, hs]
  have hn : (readSet r).Nonempty := by rw [← radialHalf_range hr]; exact Set.range_nonempty _
  obtain ⟨z, hz⟩ := hn
  obtain ⟨a, ha⟩ := oldChart_word u (hq z hz)
  let A := (lift υ a : SL₂)
  let G := fun y => A • H y
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ G :=
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A)
      (by simp)).comp hH
  have hG (y : ℍ) : oldChart h u (G y) = forgetPoint h L (oldChart h₁ v y) := by
    simp only [G, A, lift_smul, oldChart_deck, hp]
  refine ⟨G, hg, hG, ?_⟩
  have hw : ContinuousOn (fun z => G (R (W z))) (readSet r) :=
    (hg.continuous.comp R.continuous).comp_continuousOn
      (fun w hw => (hd.1 w hw).1.continuousAt.continuousWithinAt)
  have hc : EqOn (fun z => G (R (W z))) S (readSet r) := by
    refine (OrbitSurface.projection_isCoveringMap (Δ υ)).eqOn_of_comp_eqOn
      (readSet_connected hr) hw S.continuous.continuousOn ?_ hz ?_
    · intro y hy
      apply (oldPoint_isOpenEmbedding (Δ υ)).injective
      apply u.choose.symm.injective
      change oldChart h u (G (R (W y))) = oldChart h u (S y)
      rw [hG, ← hp]
      exact hq y hy
    · simpa only [G, A, lift_smul] using ha
  exact fun _ hx => hc hx


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
