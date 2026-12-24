import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReflectedOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkActive

/-! Uniform decay of the reflected moment and the intermediate boundary of a continuous path. -/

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

include he hk in
theorem small_moment (hs : 2 < 2 * g + (n + 1 - 2)) {x : V₁} (hx : x ∈ U₁) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (_ : Smooth (Y₁(y)).prestable.projection) (u : Raw),
      UniformizedBy h₁ (Y₁(y)) u → pairMoment 0 t.succ (toModuli (κ u)) < ε := by
  have hr : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [Drop.mark_active h i hs hx t hz hr] with y hy hy' u e
  obtain ⟨D,j,⟨B⟩,hb,hb',hl⟩ := hy hy' u e
  rw [pair_mirror s he u (κ u) (hk _) 0 t.succ]
  change pairMoment 0 t.succ (forgetMarking (P₁) 0 (toMarkedClass u)) < ε
  rw [(active_read h₁ hs B hb _ hb').1]
  have hp : 0 < cuff D j (toMarkedClass u) :=
    ((B.chart _).property j).trans_eq (chart_length B _ j)
  have hm : cuff D j (toMarkedClass u) < Real.sqrt (2 * ε) := by
    rw [← chart_length B,B.actualLength]
    exact hl
  have h₂ := pow_lt_pow_left₀ hm hp.le (show (2 : ℕ) ≠ 0 by decide)
  rwa [Real.sq_sqrt (by positivity),mul_comm,← div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)] at h₂

theorem hit_boundary {X : Type} [TopologicalSpace X] {k : ℝ → X}
    (hk : Continuous k) {A : Set X} (ha : IsClosed A) (h₀ : k 0 ∈ interior A)
    {t : ℝ} (ht : k t ∉ A) : ∃ u : ℝ, k u ∈ A ∧ k u ∉ interior A := by
  by_contra! hn
  have hu : range k ⊆ interior A ∪ Aᶜ := by
    rintro _ ⟨a,rfl⟩
    by_cases H : k a ∈ A
    · exact Or.inl (hn a H)
    exact Or.inr H
  have hd : Disjoint (interior A) Aᶜ := disjoint_compl_right.mono_left interior_subset
  have hi := (isPreconnected_range hk).subset_left_of_subset_union isOpen_interior
    ha.isOpen_compl hd hu ⟨k 0,mem_range_self _,h₀⟩
  exact ht (interior_subset (hi (mem_range_self t)))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
