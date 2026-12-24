import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRawContinuous
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingEqual

/-! Continuous FN angular paths and their actual reflected representatives. -/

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

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve Q i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (T : ℍ ≃ₜ ℍ) (ht : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    T ((a : PSL2) • z) = (s a : PSL2) • T z)


local notation "X₁" => BorderedWP.MarkedClass P₁ 0
open Origin

theorem turn_path (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n) (x : X₁) :
    Continuous (fun a => pairTurn h₁ 0 t.succ a x) := by
  rcases lt_or_ge (pairMoment 0 t.succ (forgetMarking (P₁) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,j,⟨B⟩,hi,hl⟩ := active_frame h₁ hs (Fin.succ_ne_zero t).symm x ha
    simp_rw [pairTurn_eq h₁ hs B hi x hl]
    apply B.chart.isInducing.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def,waistTurn_chart]
    refine continuous_const.prodMk (continuous_pi fun k => ?_)
    by_cases he' : k = j <;> simp only [he',↓reduceIte] <;> fun_prop
  simp_rw [pairTurn_inactive h₁ hs x ha]
  exact continuous_const

include he hk ht in
theorem reflected_orbit (ho : IsotopicToIdentity (T.trans vertical)) :
    ∃ k : X₁ → (Q).Orbits, Continuous k ∧
      (∀ x : X₁, ∃ r : Raw, toMarkedClass (κ r) = x ∧ k x = rawPoint h r) ∧
      ∀ (x : X₁) (r : Raw), toModuli (κ r) = forgetMarking (P₁) 0 x →
        k x = rawPoint h r := by
  let τ : Raw → Raw := fun r => ⟨_,reversal_admissible (P₁) T.symm s.symm (inverse_lift s T ht)
    (inverse_orientation T ho) (inverse_labels (P₁) s he) r⟩
  have hτ (r : Raw) (b) : (τ r).val.hom b = reflectingPSL (r.val.hom (s.symm b)) := rfl
  obtain ⟨f,hf,hf'⟩ := marked_orbit h
  let k := f ∘ classReflection s.symm τ hτ
  have hm (u : Raw) : k (toMarkedClass (κ u)) = rawPoint h u := by
    unfold k
    rw [Function.comp_apply,classReflection_mk,undo (P₁) s hk hτ u,hf']
  refine ⟨k,hf.comp (continuous_classReflection s.symm τ hτ),?_,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := Quot.exists_rep x
    refine ⟨τ v,?_,hf' (τ v)⟩
    rw [undo (P₁) s.symm hτ hk v]
    rfl
  intro x r hr
  obtain ⟨Y,hY,hf⟩ := algebraizes h₁ r
  obtain ⟨v,hv,hx⟩ := mirror_witness h s he κ hk T ht r hf x hr
  rw [← hx,hm]
  exact rawPoint_congr h (UniformizedBy.unique h₁ _ _ hv hf)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
