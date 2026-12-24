import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnalyticJacobian
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualFixedFrickeOrbifoldMeasure

/-! Analytic phases in normalized physical turns on a based short waist. -/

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

structure Phase (p q : Fin n) where
  D : ReferencePants (R₀) (P₀) g
  F : ClassicalFNCoordinates D 0
  j : I₀
  based : BasedWaist D j p q
  level : ℕ

variable (A : Phase h p q)

def phase (x : X₀) : ℝ := raw (intrinsicFN A.F) x A.j / cuff A.D A.j x

theorem phase_positive (x : X₀) (i : I₀) : 0 < cuff A.D i x :=
  ((A.F.chart x).property i).trans_eq (chart_length A.F x i)

theorem phase_continuous : Continuous (phase h A) := by
  have hh : Continuous (cuff (L := 0) A.D A.j) := by
    simp_rw [show cuff (L := 0) A.D A.j = fun z => (A.F.chart z).val.1 A.j from
      funext fun z => (chart_length A.F z A.j).symm]
    fun_prop
  have ht := ((intrinsicFN A.F).chart.continuous.subtype_val.snd)
  exact ((continuous_apply A.j).comp ht).div hh fun x => (phase_positive h A x A.j).ne'

theorem phase_shift (x : X₀) (t : ℝ) :
    phase h A (waistTurn A.F A.j t x) = phase h A x + t := by
  unfold phase
  rw [waistTurn_cuff,waistTurn_change A.F (intrinsicFN A.F)]
  have h₀ := (phase_positive h A x A.j).ne'
  rw [raw,waistTurn_chart]
  simp only [↓reduceIte,add_div,mul_div_cancel_right₀ _ h₀]

theorem phase_turn (hs : 2 < 2 * g + (n - 2)) (x : X₀) (hl : cuff A.D A.j x < turnRadius)
    (t : ℝ) : phase h A (pairTurn h p q t x) = phase h A x + t := by
  rw [pairTurn_eq h hs A.F A.based x hl,phase_shift]

theorem phase_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Raw} {x : E} (hu : AnalyticTraces u x) :
    AnalyticAt ℝ (phase h A ∘ toMarkedClass ∘ u) x :=
  (analytic_raw A.F hu A.j).div (analytic_length A.F hu A.j) (phase_positive h A _ A.j).ne'

theorem phase_regular {m : V → X₀} {x : V} (hm : Represented m x) :
    ContDiffAt ℝ 1 (phase h A ∘ m) x := by
  have ht := contDiffAt_pi.mp (intrinsic_smooth A.F hm).snd A.j
  exact ht.div (hm.cuff_regular A.F A.j) (phase_positive h A _ A.j).ne'

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
