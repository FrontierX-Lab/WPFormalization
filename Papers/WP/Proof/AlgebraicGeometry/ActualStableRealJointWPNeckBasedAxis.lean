import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick
import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! A shortest displacement gives a nontrivial segment of equality in Schwarz–Pick. -/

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
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.ParabolicCoreTailClassical


theorem bidirectional_segment (τ υ : Raw) (ψ : γ ≃* γ) (U V : ℍ → ℍ)
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ V)
    (hp₁ : ∀ a z, U (τ.val.hom a • z) = υ.val.hom (ψ a) • U z)
    (hp₂ : ∀ b z, V (υ.val.hom b • z) = τ.val.hom (ψ.symm b) • V z) :
    ∃ x y : ℍ, x ≠ y ∧ dist (U x) (U y) = dist x y := by
  have hn : ¬ IsCyclic (linearGroup (BorderedWP.markedImage τ)) :=
    fun hc => deck_not_isCyclic_of_finite_area (R₀).val (R₀).property.2
      (isCyclic_of_injective (lift τ).toMonoidHom (lift τ).injective)
  obtain ⟨A,hA⟩ := exists_actual_hyperbolic_of_noncyclic _ hn
  obtain ⟨a,rfl⟩ := (lift τ).surjective A
  let T : SL₂ := lift τ a
  let x := hyperbolicAxis T hA 0
  refine ⟨x,T • x,(hyperbolic_smul_ne T hA x).symm,le_antisymm (schwarz_pick hu x _) ?_⟩
  have he : V (U (T • x)) = T • V (U x) := by
    rw [show T = (lift τ a : SL₂) from rfl,lift_smul,hp₁,hp₂,ψ.symm_apply_apply,lift_smul]
  have hs := schwarz_pick hv (U x) (U (T • x))
  rw [he] at hs
  exact (hyperbolicAxis_displacement T hA 0).trans_le
    ((translationLength_le_displacement T _).trans hs)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
