import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRestore

/-! Holomorphic lifting of each part of the parent disk avoiding the omitted point. -/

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
local notation "D" => retainedCurve h (C₁)

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

def oldChart (z : ℍ) := f.choose.symm ((op τ) z)

theorem oldChart_smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (oldChart h f) :=
  (f.choose.symm.contMDiff.of_le (by simp)).comp
    (((oldPoint_analytic (Δ τ)).comp (OrbitSurface.analytic_projection (Δ τ))).of_le (by simp))

theorem oldChart_regular (z : ℍ) (i : Fin n) : oldChart h f z ≠ marked h i := by
  intro he
  have hh := congrArg f.choose he
  rw [oldChart,f.choose.apply_symm_apply,f.choose_spec] at hh
  exact Sum.inl_ne_inr hh

theorem restore_lift (F : ℍ → ℍ) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F)
    (ho : ∀ z, oldChart h f (F z) ≠ omittedMark h B) :
    ∃ W : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ W ∧
      ∀ z, oldChart h₁ e (W z) = restorePoint h B (oldChart h f (F z)) := by
  let T := e.choose ∘ restorePoint h B ∘ oldChart h f ∘ F
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ T :=
    (e.choose.contMDiff.of_le (by simp)).comp ((restore_holomorphic h B).comp
      ((oldChart_smooth h f).comp hF))
  have hh (z : ℍ) : T z ∈ range (oldPoint (Δ ρ)) := by
    apply (ordinary_iff ρ).mpr
    intro j hj
    apply restore_unmarked h B (oldChart_regular h f (F z)) (ho z) j
    exact e.choose.injective (hj.trans (e.choose_spec j).symm)
  obtain ⟨w,hw⟩ := hh UpperHalfPlane.I
  obtain ⟨v,rfl⟩ := OrbitSurface.projection_surjective (Δ ρ) w
  obtain ⟨W,_,he,hW⟩ := annulus_lift (Δ ρ) T ht hh UpperHalfPlane.I v hw.symm
  exact ⟨W,hW,fun z => (congrArg e.choose.symm (he z).symm).trans
    (e.choose.symm_apply_apply _)⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
