import Papers.WP.Proof.Analysis.V5Foundations.OrdinaryReuse.Basic
import Papers.WP.Proof.Analysis.V5Foundations.ActualKWTimeFlow
import Papers.WP.Proof.Volumes.V5Foundations.ActualFiniteShiftedStringFlow
import Papers.WP.Proof.Statements.StringFlow
import Papers.WP.Proof.Intersection.TauPotential
import Papers.WP.Proof.Intersection.FullString
import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory

/-! The actual factorial-series string-time flow and constructed numerical
formal tau potential. No actual DM realization is claimed by these proposals. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter Asymptotics
open scoped _root_.Topology BigOperators

/-- Blueprint v5:claim:finite-string-flow. The explicit times are the actual
convergent exponential of the string vector field, not just renamed functions. -/
theorem kw_time_flow (x Y : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => initialKWTime x (k+j)*Y^j/(j.factorial:ℝ))
      (flowedKWTime x Y k + if k=0 then Y else 0) ∧
    HasDerivAt (fun t => flowedKWTime x t k)
      (flowedKWTime x Y (k+1) - if k=0 then 1 else 0) Y := by
  exact WP.V5.FoundationsStringProof.kw_time_flow_proved x Y k

/-- Blueprint v5:claim:finite-string-flow. The finite-background derivative
hierarchy, initial identification and analytic continuation on the physical
interval give the same actual numerical cusp series at every stable derivative.
In particular no unstable genus-zero derivative is inserted. -/
theorem finite_shifted_string_flow (P : PsiTheory) (g n : ℕ) (hs : Stable g n) :
    AnalyticOnNhd ℝ (fun Y => shifted P g (List.replicate n 0) Y) (Ico (0:ℝ) y₀) ∧
    shifted P g (List.replicate n 0) 0 = markedF P g n 0 ∧
    (∀ Y ∈ Ico (0:ℝ) y₀,
      HasDerivAt (fun t => shifted P g (List.replicate n 0) t)
        (a Y*shifted P g (List.replicate (n+1) 0) Y) Y ∧
      shifted P g (List.replicate n 0) Y = markedF P g n (XR Y)) := by
  exact WP.V5.FoundationsStringProof.finite_shifted_string_flow_proved P g n hs

/-- Blueprint v5:ext:kdv, on the constructed normalized formal tau potential.
The genus/descendant coefficient transfer is given by the existing numerical
PsiTheory producer and the original KdV descendant theorems. Actual DM
identification is a separate common-object obligation. -/
theorem formal_kw_first_kdv :
    let F := WP.Analysis.DifferentialPolynomials.topologicalTauPotential
    MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 F) =
      (1/2:ℚ) • (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0 F))^2 +
      (1/12:ℚ) • (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0
        (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0 F)))) := by
  exact WP.V5.FoundationsOrdinaryReuse.formal_kw_first_kdv_proved

end WP.V5.Task2.Foundations
