import Papers.WP.Proof.Geometry.CompactRadialMeasurability.RightContinuity
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison
import Papers.WP.Proof.Geometry.CompactGHPQuotient
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Borel radial cumulative mass on the actual compact GHP class. The proof
uses the original SUM metric; no Polish/standard-Borel source is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem compact_class_distance_mk (X Y : CompactPointedMeasured) :
    compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured :=
  CompactGHPQuotient.representative_inf_eq X Y

theorem compact_class_distance_self (x : CompactGHP) : compactGHPDistance x x = 0 :=
  (CompactGHPQuotient.metric_axioms.2.2.2 x x).mpr rfl

theorem closedBallMass_upperSemicontinuous (r : ℝ) :
    UpperSemicontinuous (fun x : CompactGHP => closedBallMass x r) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  induction x using Quot.ind with
  | mk X =>
    change X.measure (closedBall X.root r) < a at hx
    obtain ⟨ε,hε,hbound⟩ := exists_radial_mass_margin X r a hx
    let U : Set CompactGHP := {q | compactGHPDistance (toCompactGHP X) q < ε}
    have hU : IsOpen U := by
      apply TopologicalSpace.isOpen_generateFrom_of_mem
      exact ⟨toCompactGHP X, ε, hε, rfl⟩
    have hxU : toCompactGHP X ∈ U := by
      change compactGHPDistance (toCompactGHP X) (toCompactGHP X) < ε
      rw [compact_class_distance_self]
      exact hε
    apply Filter.mem_of_superset (hU.mem_nhds hxU)
    intro q hq
    induction q using Quot.ind with
    | mk Y =>
      change compactGHPDistance (toCompactGHP X) (toCompactGHP Y) < ε at hq
      rw [compact_class_distance_mk] at hq
      have hdist : compactGHP Y.toPointedMeasured X.toPointedMeasured < ε := by
        rw [(Classical.compact_finite_rooted_ghp Y X Y).2.1]
        exact hq
      change Y.measure (closedBall Y.root r) < a
      exact (ball_mass_le_of_compactGHP_lt Y X r ε hε hdist).trans_lt hbound

theorem measurable_closedBallMass (r : ℝ) : Measurable (fun x : CompactGHP => closedBallMass x r) :=
  (closedBallMass_upperSemicontinuous r).measurable

end WP.V5.MeasuredGeometry.RadialClass
