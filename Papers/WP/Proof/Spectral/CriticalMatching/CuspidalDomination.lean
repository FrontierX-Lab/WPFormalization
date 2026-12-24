import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Papers.WP.Proof.Spectral.Cusps.CriticalCuspTargets

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMatching
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ)
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- Actual cuspidal modes form subspaces of the SAME actual eigenspaces. -/
theorem cuspidalLowMeasure_le_total :
    Cusps.cuspidalLowMeasure C hG ≤ ActualOperator.lowEnergyMeasure Γ hG := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Cusps.cuspidalLowMeasure,ActualOperator.lowEnergyMeasure,
    Measure.sum_apply _ hB,Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum
  intro e
  split_ifs
  · simp only [Measure.smul_apply,smul_eq_mul]
    gcongr
    exact extendedDimension_mono inf_le_left
  · exact le_rfl

/-- The analogous residual domination does not assume a spectral split. -/
theorem residualLowMeasure_le_total :
    Cusps.residualLowMeasure C hG ≤ ActualOperator.lowEnergyMeasure Γ hG := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Cusps.residualLowMeasure,ActualOperator.lowEnergyMeasure,
    Measure.sum_apply _ hB,Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_tsum
  intro e
  split_ifs with hp
  · simp only [Measure.smul_apply,smul_eq_mul]
    gcongr
    apply extendedDimension_mono
    rw [Cusps.residualEigenspace,ite_eq_left
      (show 0 ≤ e.val ∧ e.val < 1/4 from e.property)]
    exact inf_le_left
  · exact le_rfl

/-- A zero genuine cusp eigenspace on the window forces the literal count
to vanish. The statement uses extended dimensions, not `infinite.finrank=0`. -/
theorem cuspidal_window_zero_of_eigenspaces_bot (t : ℝ)
    (hzero : ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t →
      Cusps.cuspidalEigenspace C hG e.val = ⊥) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 := by
  have hB : MeasurableSet {e : ActualOperator.LowEnergy | e.val ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  rw [Cusps.cuspidalLowMeasure,Measure.sum_apply _ hB]
  apply ENNReal.tsum_eq_zero.mpr
  intro e
  by_cases hp : 0 < e.val
  · by_cases ht : e.val ≤ t
    · rw [ite_eq_left hp,hzero e hp ht,extendedDimension_bot]
      simp
    · simp [hp,Measure.smul_apply,ht]
  · simp [hp]

/-- A closed positive-energy window has zero cuspidal multiplicity exactly
when every actual cuspidal eigenspace in that window is zero. -/
theorem cuspidal_window_zero_iff (t : ℝ) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 ↔
      ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t →
        Cusps.cuspidalEigenspace C hG e.val = ⊥ := by
  classical
  refine ⟨?_, cuspidal_window_zero_of_eigenspaces_bot Γ C hG t⟩
  intro hZero e hp ht
  by_contra hBot
  have hB : MeasurableSet {e : ActualOperator.LowEnergy | e.val ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hle : extendedDimension (Cusps.cuspidalEigenspace C hG e.val) ≤
      Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} := by
    rw [Cusps.cuspidalLowMeasure, Measure.sum_apply _ hB]
    have h := ENNReal.le_tsum (f := fun z : ActualOperator.LowEnergy =>
      (if 0 < z.val then extendedDimension (Cusps.cuspidalEigenspace C hG z.val) •
        Measure.dirac z else (0 : Measure ActualOperator.LowEnergy)) {x | x.val ≤ t}) e
    simpa [hp, ht, Measure.smul_apply] using h
  rw [hZero] at hle
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1))
    ((one_le_extendedDimension_of_ne_bot _ hBot).trans hle)

/-- Counts stay extended nonnegative; domination is before any `toReal`. -/
theorem cuspidal_window_count_le (t : ℝ) :
    Cusps.cuspidalLowMeasure C hG {e | 0 < e.val ∧ e.val ≤ t} ≤
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} :=
  ((cuspidalLowMeasure_le_total Γ C hG) _).trans
    (measure_mono (fun _ h => h.2))

section Source
universe u v w
variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc)
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Joint
open WP.External

/-- Exact original actualLowPoint window count, under normal counting
packaging, equals the finite spectral-subspace dimension on the same X. -/
theorem source_actualLowPoint_window_eq_finrank (F : AllLiftedFamilies B)
    (g n : ℕ) (hs : WP.Stable g n) (K : LowCountingCertificate (F g n hs))
    (t : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    (actualLowPoint (F g n hs) K X).toMeasure {e | e.val ≤ t} =
      (Module.finrank ℂ (actualWindowSpace ((F g n hs).lift X).group
        ((F g n hs).graph X) t) : ℝ≥0∞) :=
  actualLowMeasure_window_eq_finrank ((F g n hs).lift X).group
    ((F g n hs).graph X) t

/-- The uniform-source cusp count in the original target is dominated by its
actual total window count on the same X, lift, operator, and zero-mode rule. -/
theorem source_cuspWindowCount_le_total (F : AllLiftedFamilies B)
    (D : AllCuspData B F) (g n : ℕ) (hs : WP.Stable g n) (ε : ℝ)
    (X : G.Moduli g n (fun _ => 0)) :
    cuspWindowCount B F D g n hs ε X ≤
      actualLowVariable (F g n hs) X {e | e.val ≤ 1/4-ε} :=
  cuspidal_window_count_le ((F g n hs).lift X).group (D.atlas g n hs X)
    ((F g n hs).graph X) (1/4-ε)

/-- Literal expected-count domination, with true nonnegative integrals. -/
theorem source_expected_cuspWindowCount_le_total (F : AllLiftedFamilies B)
    (D : AllCuspData B F) (g n : ℕ) (hs : WP.Stable g n) (ε : ℝ) :
    (∫⁻ X, cuspWindowCount B F D g n hs ε X ∂wpProbability G g n) ≤
      ∫⁻ X, actualLowVariable (F g n hs) X {e | e.val ≤ 1/4-ε}
        ∂wpProbability G g n :=
  lintegral_mono (source_cuspWindowCount_le_total B F D g n hs ε)

theorem source_cuspWindowCount_le_finrank (F : AllLiftedFamilies B)
    (D : AllCuspData B F) (g n : ℕ) (hs : WP.Stable g n) (ε : ℝ)
    (X : G.Moduli g n (fun _ => 0)) :
    cuspWindowCount B F D g n hs ε X ≤
      (Module.finrank ℂ (actualWindowSpace ((F g n hs).lift X).group
        ((F g n hs).graph X) (1/4-ε)) : ℝ≥0∞) :=
  (source_cuspWindowCount_le_total B F D g n hs ε X).trans_eq
    (actualLowMeasure_window_eq_finrank ((F g n hs).lift X).group
      ((F g n hs).graph X) (1/4-ε))

end Source
end WP.V5.Stage1.CriticalMatching
