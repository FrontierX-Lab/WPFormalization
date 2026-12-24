import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CutIntegral
import Papers.WP.Proof.Critical.CutOrbitEnvelope
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Actual SAME-G WP source occurrence is bounded by the actual cut-model
prefactor and the TRUE simplex integral. The reciprocal r! is proved from
physical orderings, independently of the orientation coefficient <=1. -/
theorem original_twoSide_occurrence_integral_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ} (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hr : 1 ≤ r) (o : T.Orbit g n r) (hD : TwoSide (T.cut o)) (L : ℝ) (hL : 0 ≤ L) :
    wpProbability G g n {X | ∃ f : Fin r → H.Primitive g n X,
        orbitLengthPredicate T o L X f} ≤
      (r.factorial:ℝ≥0∞)⁻¹ * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
        ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
  have hParent : Stable g n := by unfold Stable;omega
  have h11 : (g,n)≠(1,1) := by intro he;have h:=congrArg Prod.fst he;omega
  have h20 : (g,n)≠(2,0) := by intro he;have h:=congrArg Prod.fst he;omega
  have hV : 0 < cuspVolume G g n :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hM : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hParent (by simp))).symm
  have hne : (ENNReal.ofReal (cuspVolume G g n))≠0 := (ENNReal.ofReal_pos.mpr hV).ne'
  have hB (c : Fin (T.cut o).components) : 1 ≤ (T.cut o).boundaryCount c :=
    CutGraphData.boundaryCount_pos (T.cut o) hr (T.cut_connected o) c
  have hVol := actual_cut_simplex_integral_upper G (T.cut o) (T.cut_stable o) hB hr L hL
  have hwp : (∫⁻X,T.orbitSum o (sumLengthTest r L) X ∂wpProbability G g n) ≤
      (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) := by
    rw [wpProbability,lintegral_smul_measure,hM,
      MI.orbit_integral o hParent h11 h20 _ (sumLengthTest_measurable r L)]
    apply (mul_le_mul' le_rfl
      ((mul_le_mul' (cut_orbit_coefficient_le_one T o) le_rfl).trans_eq (one_mul _))).trans
    exact mul_le_mul' le_rfl hVol
  calc
    _ ≤ (r.factorial:ℝ≥0∞)⁻¹ *
        ∫⁻X,T.orbitSum o (sumLengthTest r L) X ∂wpProbability G g n :=
      twoSide_occurrence_le_integral T MI RG o hD L
    _ ≤ (r.factorial:ℝ≥0∞)⁻¹ * ((ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        ENNReal.ofReal (cutCuspVolume P (T.cut o)*Real.exp L*L^(2*r)/((2*r).factorial:ℝ))) :=
      mul_le_mul' le_rfl hwp
    _ = _ := by rw [WP.Geometry.cuspVolume_eq_volumeModel P G g n hParent];ring

end WP.V5.CompetingCuts
