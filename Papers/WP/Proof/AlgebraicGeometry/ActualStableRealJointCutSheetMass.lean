import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetPlot

/-! Locally finite sheetMass on the actual set of distinct chart functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

variable (A : Phase h p q)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

def sheetMassTerm (b : Sheet h A) (x : X₀) :=
  b.val.1 x * turnWindow (b.val.2 x)

def sheetMass (x : X₀) : ℝ := ∑' b, sheetMassTerm h A b x

theorem sheetMassTerm_nonneg (b : Sheet h A) (x : X₀) : 0 ≤ sheetMassTerm h A b x :=
  by
    obtain ⟨u,rfl⟩ := sheet_surjective h A b
    exact mul_nonneg (sheetRest_nonneg h A _) (turnWindow_nonneg _)

theorem sheetMass_nonneg (x : X₀) : 0 ≤ sheetMass h A x :=
  tsum_nonneg fun b => sheetMassTerm_nonneg h A b x

theorem sheetMass_finite (x : X₀) :
    ∃ S : Finset (Sheet h A), ∀ᶠ y in 𝓝 x, ∀ b, b ∉ S → sheetMassTerm h A b y = 0 := by
  obtain ⟨S,hS⟩ := sheetRest_finite h A x
  refine ⟨S,?_⟩
  filter_upwards [hS] with y hy b hb
  unfold sheetMassTerm
  rcases hy b hb with he|he
  · rw [he,zero_mul]
  rw [turnWindow_zero (fun h => he (Ioo_subset_Icc_self h)),mul_zero]

theorem sheetMass_summable (x : X₀) : Summable (fun b => sheetMassTerm h A b x) := by
  obtain ⟨S,hS⟩ := sheetMass_finite h A x
  exact summable_of_ne_finset_zero hS.self_of_nhds

theorem sheetMass_marking (b : B₀) (x : X₀) :
    sheetMass h A (move (P₀) 0 C₀ b x) = sheetMass h A x := by
  obtain ⟨e,he⟩ := sheet_change h A b
  unfold sheetMass
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [sheetMassTerm,sheetMassTerm,(he u x).1,(he u x).2]

theorem sheetMass_regular {m : E → X₀} {x : E} (hk : k ≤ ∞) (hu : sheetTurnPlot h (p := p) (q :=
  q) k m x) :
    ContDiffAt ℝ k (sheetMass h A ∘ m) x := by
  obtain ⟨S,hS⟩ := sheetMass_finite h A (m x)
  have hv : ContDiffAt ℝ k (fun z => ∑ b ∈ S, sheetMassTerm h A b (m z)) x := by
    refine ContDiffAt.sum fun b _ => ?_
    obtain ⟨b,rfl⟩ := sheet_surjective h A b
    obtain ⟨ha,hb⟩ := hu.2 A b
    exact ha.mul ((turnWindow_smooth.of_le hk).contDiffAt.comp x hb)
  apply hv.congr_of_eventuallyEq
  filter_upwards [hu.1.eventually hS] with z hz
  exact tsum_eq_sum hz

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
