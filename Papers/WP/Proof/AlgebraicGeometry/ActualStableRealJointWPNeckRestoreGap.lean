import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMovingGap

/-! A retained injectivity bound applies to a deleted pair at every lift of a restored point. -/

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

theorem gap_at_restore {K : Set ℍ} {δ : ℝ} (hgap : CentreGap h τ K δ)
    (t : Fin n) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    {z w : ℍ} (hz : z ∈ K) (hw : oldChart h₁ e w = restorePoint h B (oldChart h f z)) (d : β) :
    δ ≤ dist (ρ.val.hom d • w) (ρ.val.hom (b*a) • ρ.val.hom d • w) := by
  obtain ⟨H, hH, hp⟩ := forget_lift h B e f
  obtain ⟨c, hc, _, he⟩ := Deletion.waist h B e f H hH.continuous hp t a b ha hb
  let y := ρ.val.hom d • w
  have hy : oldChart h f (H y) = oldChart h f z := by
    have hq : oldChart h f (H y) = forgetPoint h B (oldChart h₁ e y) := Surface.ext (hp y)
    rw [hq, oldChart_deck, hw, forget_restore]
  obtain ⟨m, hm⟩ := oldChart_word f hy.symm
  obtain ⟨p, rfl⟩ := (lift τ).surjective c
  have hn : m⁻¹ * p * m ≠ 1 := by
    intro hi
    have hv : p = 1 := by
      calc
        p = m * (m⁻¹ * p * m) * m⁻¹ := by group
        _ = 1 := by rw [hi]; group
    exact hc.1 (by rw [hv, map_one])
  have hs := schwarz_pick hH y (ρ.val.hom (b*a) • y)
  rw [he, lift_smul, ← hm, ← mul_smul] at hs
  have hh := hgap z hz _ hn
  rw [map_mul, map_mul, map_inv, mul_assoc, mul_smul] at hh
  rw [← (isometry_smul ℍ (τ.val.hom m)).dist_eq, smul_inv_smul] at hh
  exact hh.trans hs


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
