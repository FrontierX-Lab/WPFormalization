import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRestoreGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairMirror

/-! Reflected turn patches still transfer holomorphically. -/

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

include hk in
theorem mirrored_patch {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    (i : J₀) (u v : Raw) {U : Set ℍ} (hu : IsPreconnected U) (hn : U.Nonempty)
    (ha : ∀ z ∈ U, ∀ d : β, physicalLength ((κ u).val.hom (D.axis i).deck) <
      dist (u.val.hom d • z) (u.val.hom (s (D.axis i).deck) • u.val.hom d • z))
    (a : ℝ) (hw : toMarkedClass (κ v) = waistTurn F i a (toMarkedClass (κ u))) :
    ∃ k : PSL2, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => k • z) ∧
      ∀ d : β, ∀ z ∈ U, u.val.hom d • z ∈ U → v.val.hom d = k * u.val.hom d * k⁻¹ := by
  have hA : ∀ z ∈ vertical '' U, ∀ d : β, physicalLength ((κ u).val.hom (D.axis i).deck) <
      dist ((κ u).val.hom d • z) ((κ u).val.hom (D.axis i).deck • (κ u).val.hom d • z) := by
    rintro _ ⟨y, hy, rfl⟩ d
    rw [hk u d, hk u (D.axis i).deck, ← vertical_action, ← vertical_action]
    rw [← hk]
    exact (ha y hy (s d)).trans_eq (verticalReflectIsometry.dist_eq _ _).symm
  obtain ⟨k, _, ht⟩ := turn_patch F i (κ u) (κ v)
    (hu.image _ vertical.continuous.continuousOn) (hn.image _) hA a hw
  refine ⟨reflectingPSL k, ?_, ?_⟩
  · obtain ⟨A, hA'⟩ := QuotientGroup.mk_surjective (reflectingPSL k)
    rw [← hA']
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  · intro d z hz hw'
    obtain ⟨b, rfl⟩ := s.surjective d
    have hy : (κ u).val.hom b • vertical z ∈ vertical '' U := by
      rw [hk, ← vertical_action]
      exact mem_image_of_mem _ hw'
    have heq := ht b (vertical z) (mem_image_of_mem _ hz) hy
    rw [hk, hk] at heq
    have hmain := congrArg reflectingPSL heq
    rwa [map_mul, map_mul, map_inv, reflectingPSL_involutive, reflectingPSL_involutive] at hmain

include he in
theorem signed_label (i : Fin (n + 1)) (w : β)
    (hw : pslConjugateOrInverse ((P₁).generator i) w) :
    pslConjugateOrInverse ((P₁).generator i) (s w) := by
  obtain ⟨d, hd⟩ := isConj_iff.mp (he i)
  exact pslConjugateOrInverse_equivalence.trans ⟨d, Or.inr hd.symm⟩
    (pslConjugateOrInverse_map s hw)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
