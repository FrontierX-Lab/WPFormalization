import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRetainedDeck

/-! The retained deck isomorphism is compatible with both orientations of the marking change. -/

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

theorem retained_equivalence (J : Surface h C ≃ₜ Surface h C') (S : ℍ ≃ₜ ℍ)
    (hs : ∀ y, oldChart h u (S y) = J (oldChart h f y)) :
    ∃ ψ : γ ≃* γ, (∀ a z, S (τ.val.hom a • z) = υ.val.hom (ψ a) • S z) ∧
      ∀ b w, S.symm (υ.val.hom b • w) = τ.val.hom (ψ.symm b) • S.symm w := by
  have hv (z w : ℍ) (he : oldChart h f z = oldChart h f w) :
      oldChart h u (S z) = oldChart h u (S w) := by rw [hs, hs, he]
  have hk (z w : ℍ) (he : oldChart h u z = oldChart h u w) :
      oldChart h f (S.symm z) = oldChart h f (S.symm w) := by
    apply J.injective
    rw [← hs, ← hs, S.apply_symm_apply, S.apply_symm_apply, he]
  choose p hp using retained_deck h f u S hv
  choose q hq using retained_deck h u f S.symm hk
  let o := UpperHalfPlane.I
  have lh (a : γ) : q (p a) = a := by
    apply returns_unique h (τ := τ) o
    have he := hq (p a) (S o)
    rw [← hp, S.symm_apply_apply, S.symm_apply_apply] at he
    exact he.symm
  have rh (b : γ) : p (q b) = b := by
    apply returns_unique h (τ := υ) o
    have he := hp (q b) (S.symm o)
    rw [← hq, S.apply_symm_apply, S.apply_symm_apply] at he
    exact he.symm
  have hm (a b : γ) : p (a * b) = p a * p b := by
    apply returns_unique h (τ := υ) (S o)
    rw [← hp, map_mul, mul_smul, hp, hp, map_mul, mul_smul]
  exact ⟨⟨⟨p, q, lh, rh⟩, hm⟩, hp, hq⟩

theorem relative_lifts (J : Surface h C ≃ₜ Surface h C')
    (hj : ∀ i, J (marked h i) = marked h i)
    (R : ℍ ≃ₜ ℍ)
    (he : ∀ z, J (forgetPoint h B (oldChart h₁ e z)) = forgetPoint h L (oldChart h₁ v (R z))) :
    ∃ (S : ℍ ≃ₜ ℍ) (ψ : γ ≃* γ), (∀ z, oldChart h u (S z) = J (oldChart h f z)) ∧
      (∀ z, oldChart h f (S.symm z) = J.symm (oldChart h u z)) ∧
      (∀ a z, S (τ.val.hom a • z) = υ.val.hom (ψ a) • S z) ∧
      ∀ b w, S.symm (υ.val.hom b • w) = τ.val.hom (ψ.symm b) • S.symm w := by
  obtain ⟨H, _, hh⟩ := forget_lift h B e f
  obtain ⟨G, _, hg⟩ := forget_lift h L v u
  let o := UpperHalfPlane.I
  have ho : J (oldChart h f (H o)) = oldChart h u (G (R o)) :=
    (congrArg J (Surface.ext (hh o))).trans ((he o).trans (Surface.ext (hg (R o))).symm)
  obtain ⟨S, _, hs⟩ := retained_lift h f u J hj _ _ ho
  obtain ⟨ψ, hp, hq⟩ := retained_equivalence h f u J S hs
  refine ⟨S, ψ, hs, fun z => ?_, hp, hq⟩
  apply J.injective
  rw [← hs, S.apply_symm_apply, J.apply_symm_apply]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
