import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFilledMarkings
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathBetween

/-! Lift a marked homeomorphism of retained surfaces and identify its return words. -/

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

open WP.V5.Spectral.ActualCuspCountProof

theorem retained_lift (J : Surface h C ≃ₜ Surface h C')
    (hj : ∀ i, J (marked h i) = marked h i) (z w : ℍ)
    (he : J (oldChart h f z) = oldChart h u w) :
    ∃ S : ℍ ≃ₜ ℍ, S z = w ∧ ∀ y, oldChart h u (S y) = J (oldChart h f y) := by
  let G : CofiniteSurfaceGroup := ⟨markedImage τ, (completeMarking τ).property.cofinite⟩
  let G' : CofiniteSurfaceGroup := ⟨markedImage υ, (completeMarking υ).property.cofinite⟩
  refine lift_between (G := G) (G' := G') (markedImagePeripheral (completeMarking τ))
    (markedImagePeripheral (completeMarking υ)) (f.choose.symm.toHomeomorph.trans J)
    u.choose.symm.toHomeomorph ?_ z w he
  intro i
  change J (f.choose.symm (markedCentre τ i)) = u.choose.symm (markedCentre υ i)
  rw [← f.choose_spec, ← u.choose_spec, f.choose.symm_apply_apply, u.choose.symm_apply_apply, hj]

theorem returns_unique (z : ℍ) {a b : γ} (he : τ.val.hom a • z = τ.val.hom b • z) :
    a = b := by
  apply (lift τ).injective
  apply IsCancelSMul.right_cancel _ _ z
  rw [← lift_smul, ← lift_smul] at he
  exact he

theorem retained_deck (S : ℍ ≃ₜ ℍ)
    (hs : ∀ z w, oldChart h f z = oldChart h f w → oldChart h u (S z) = oldChart h u (S w))
    (a : γ) : ∃ b : γ, ∀ z, S (τ.val.hom a • z) = υ.val.hom b • S z := by
  obtain ⟨b, hb⟩ := oldChart_word u (hs _ _ (oldChart_deck h f a UpperHalfPlane.I).symm)
  refine ⟨b, ?_⟩
  let A := (lift τ a : SL₂)
  let D := (lift υ b : SL₂)
  have he : (fun z => S (A • z)) = (fun z => D • S z) := by
    apply (OrbitSurface.projection_isCoveringMap (Δ υ)).eq_of_comp_eq
      (S.continuous.comp (isometry_smul ℍ A).continuous)
      ((isometry_smul ℍ D).continuous.comp S.continuous) _ UpperHalfPlane.I
    · exact (by simpa only [A, D, Function.comp_apply, lift_smul] using hb.symm)
    · funext z
      apply (oldPoint_isOpenEmbedding (Δ υ)).injective
      apply u.choose.symm.injective
      change oldChart h u (S ((lift τ a : SL₂) • z)) = oldChart h u ((lift υ b : SL₂) • S z)
      rw [lift_smul, lift_smul, oldChart_deck]
      exact hs _ _ (oldChart_deck h f a z)
  intro z
  simpa only [A, D, lift_smul] using congrFun he z


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
