import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReflectedOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCircle

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

variable {D : ReferencePants (actualWPReference g (n + 1) (stable_succ hr))
    (actualWPPeripheral g (n + 1) (stable_succ hr)) g} (F : ClassicalFNCoordinates D 0)

theorem waist_joint (i : I₁) :
    Continuous (fun p : X₁ × ℝ => waistTurn F i p.2 p.1) := by
  apply F.chart.isInducing.continuous_iff.mpr
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, waistTurn_chart, ← chart_length F, raw]
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun j => ?_)
  by_cases h : j = i <;> simp only [h, ↓reduceIte] <;> fun_prop

include F in
theorem waist_scale (i j : I₁) (hij : i ≠ j) (m : X₁) :
    ∃ f : Set.Ioi (0 : ℝ) → X₁, Continuous f ∧
      (∀ a, cuff D i (f a) = a.val ∧ cuff D j (f a) = cuff D j m) ∧
      ∃ b, f b = m := by
  let L := (F.chart m).val.1
  let G := fun a : Set.Ioi (0 : ℝ) => fun k => if k = i then a.val else L k
  have hG (a : Set.Ioi (0 : ℝ)) (k : I₁) : 0 < G a k := by
    unfold G
    split
    · exact a.property
    exact (F.chart m).property k
  let f := fun a : Set.Ioi (0 : ℝ) =>
    F.chart.symm ⟨(G a, (F.chart m).val.2), hG a⟩
  refine ⟨f, ?_, ?_, ⟨(⟨L i, (F.chart m).property i⟩ : Set.Ioi (0 : ℝ)), ?_⟩⟩
  · apply F.chart.symm.continuous.comp
    refine Continuous.subtype_mk ((continuous_pi fun k => ?_).prodMk continuous_const) _
    by_cases h : k = i <;> simp only [G, h, ↓reduceIte] <;> fun_prop
  · intro a
    simp [← chart_length F, f, G, L, hij.symm]
  apply F.chart.injective
  unfold f
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext k
  by_cases h : k = i <;> simp [G, L, h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
