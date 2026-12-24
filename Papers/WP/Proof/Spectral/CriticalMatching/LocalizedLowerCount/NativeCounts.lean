import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.LiteralProbability
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! The two original §15 counts use the literal closed surface operator
and the original two-cusp waists with the literal funnel spectral bottom. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u v w

namespace WP.V5.Stage1.LocalizedLowerCount
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.AmbientSpectral WP.V5.AmbientMultiplicity WP.V5.Spectral WP.V5.Spectral.FullMultiplicity
open WP.V5.Spectral.LowEnergyTailTransfer WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.GoodPantsLowerCount
open scoped ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)

/-- The actual positive point measure on the chosen WP surface. Its
counting properties follow from the finite complete eigenspace enumeration. -/
def originalCriticalLowPoint {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : WP.Probability.PointMeasure ActualOperator.LowEnergy :=
  actualLowPoint (literalFamily W (closed_source_graph_certificates W) g n hs)
    (native_low_counting_certificate W (closed_source_graph_certificates W) S RH hs) X

include RH in
/-- The paper's compact prefix counts are simultaneously Borel. The first
is the full indexed multiplicity on the actual surface and the second is
finite and uses its original primitive two-cusp waists. -/
theorem original_critical_physical_and_waist_counts {g n : ℕ} (hs : WP.Stable g n)
    (t : ℝ) (ht : t < 1/4) :
    let N := fun X => ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (closed_source_graph_certificates W g n hs X) {e | e.val ≤ t}
    let Z := fun X : G.Moduli g n (fun _ => 0) => literalPantsEnergyCount H X t
    Measurable N ∧ Measurable Z ∧
      (∀ X, N X = (huangPositiveCount S X t : ℝ≥0∞)) ∧
      (∀ X : G.Moduli g n (fun _ => 0), Finite {γ : H.Primitive g n X //
        actualFunnelEnergy literalFunnelFamily ⟨H.length γ, H.length_pos γ⟩ ≤ t ∧
          ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card = 2}) := by
  classical
  dsimp only
  have hRead (X : G.Moduli g n (fun _ => 0)) :
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (closed_source_graph_certificates W g n hs X) = sourceEnergyMeasure S X :=
    actual_lowEnergyMeasure_eq_source S A RH B W (closed_source_graph_certificates W) g n hs X
  have hEmpty (X : G.Moduli g n (fun _ => 0)) (ht0 : ¬ 0 < t) :
      IsEmpty {γ : H.Primitive g n X // modelEnergy (H.length γ) ≤ t ∧
        ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card = 2} :=
    ⟨fun γ => ht0 ((modelEnergy_positive _ (H.length_pos γ.val)).trans_le γ.property.1)⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [hRead]
    exact source_prefix_measurable S g n t ht
  · simp_rw [literal_pants_energy_count_eq]
    by_cases ht0 : 0 < t
    · exact pantsEnergyCount_measurable H t ht0 ht
    · have hZero (X : G.Moduli g n (fun _ => 0)) : pantsEnergyCount H X t = 0 := by
        let := hEmpty X ht0
        exact Nat.card_of_isEmpty
      simp_rw [hZero]
      exact measurable_const
  · intro X
    rw [hRead,source_prefix_as_nat_tsum S X t ht]
    let E := {j : ℕ | ∃ e : ℝ, S.positiveEigenvalue X j = some e ∧ e ≤ t}
    let hFin := RH.finite_below g n X t ht
    change ∑' j : ℕ, (if j ∈ E then (1 : ℝ≥0∞) else 0) = (Nat.card E : ℝ≥0∞)
    rw [tsum_eq_sum (s := hFin.toFinset)]
    · calc
        _ = ∑ _ ∈ hFin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl (fun j hj => ite_eq_left (hFin.mem_toFinset.mp hj))
        _ = _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_coe_set_eq]
          exact congrArg (fun k : ℕ => (k : ℝ≥0∞)) (Set.ncard_eq_toFinset_card _ hFin).symm
    · intro j hj
      exact ite_eq_right (fun h => hj (hFin.mem_toFinset.mpr h))
  · intro X
    simp_rw [actual_funnel_spectral_bottom]
    by_cases ht0 : 0 < t
    · exact pantsEnergyCount_finite H X t ht0 ht
    · let := hEmpty X ht0
      infer_instance

/-- Substitution in the original localized count event uses a proof of the
same counting properties, so the old probability conclusion transfers
without changing the operator or selecting a new eigenfunction list. -/
theorem original_critical_count_eq_source (S₀ : SpectralGeometry H)
    (_realization : AmbientSpectralRealization A S₀) {g n : ℕ} (hs : WP.Stable g n)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (t : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (closed_source_graph_certificates W g n hs X) {e | e.val ≤ t} =
      sourcePositiveCount W (closed_source_graph_certificates W) R g n t X := by
  rw [sourcePositiveCount_of_stable W (closed_source_graph_certificates W) R g n hs t X]
  rfl

end WP.V5.Stage1.LocalizedLowerCount
