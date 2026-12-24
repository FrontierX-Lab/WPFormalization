import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineMixing.GenericTVBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity
import Mathlib.Analysis.SpecificLimits.Basic

/-! The source's geometric terminal-type TV convergence for the SAME literal
spine kernel. Finite Markov iterates suffice; no infinite trajectory is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.SpineMixing
open Set MeasureTheory ProbabilityTheory Filter
open WP.V5.Brownian.SpineKernel
open scoped Topology

noncomputable def terminalTypeLaw (n:ℕ) (θ:SpineType) : ProbabilityMeasure SpineType:=
  ⟨(actualSpineKernel^n) θ,by let :=kernel_pow_markov actualSpineKernel n;infer_instance⟩

noncomputable def stationaryTypeLaw : ProbabilityMeasure SpineType:=
  ⟨actualStationaryMeasure,inferInstance⟩

lemma terminalTypeLaw_measure (n:ℕ) (θ:SpineType) :
    (terminalTypeLaw n θ).toMeasure=(actualSpineKernel^n) θ := rfl

lemma stationaryTypeLaw_measure : stationaryTypeLaw.toMeasure=actualStationaryMeasure := rfl

theorem actual_terminal_type_geometric_tv : ∃ε:ℝ,0<ε ∧ ε≤1 ∧
    (∀θ:SpineType,ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ) ∧
    (∀n:ℕ,∀θ:SpineType,WP.V5.Brownian.Classical.totalVariationDistance
      (terminalTypeLaw n θ) stationaryTypeLaw≤(1-ε)^n) ∧
    (∀θ:SpineType,Tendsto (fun n:ℕ=>WP.V5.Brownian.Classical.totalVariationDistance
      (terminalTypeLaw n θ) stationaryTypeLaw) atTop (𝓝 0)) := by
  obtain ⟨ε,he,he1,hminor⟩:=actualSpineKernel_doeblin
  have hbound (n:ℕ) (θ:SpineType):WP.V5.Brownian.Classical.totalVariationDistance
      (terminalTypeLaw n θ) stationaryTypeLaw≤(1-ε)^n :=
    doeblin_tv_bound actualSpineKernel actualStationaryMeasure actualSpineKernel_invariant
      ε he.le he1 hminor n θ
  refine ⟨ε,he,he1,hminor,hbound,?_⟩
  intro θ
  apply squeeze_zero (fun n=>probability_tv_nonneg (terminalTypeLaw n θ) stationaryTypeLaw)
    (fun n=>hbound n θ)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr he1) (by linarith)

end WP.V5.Brownian.SpineMixing
