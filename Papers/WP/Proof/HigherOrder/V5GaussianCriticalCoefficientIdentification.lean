import Papers.WP.Proof.HigherOrder.V5GaussianPhysicalCoefficientIdentification
import Papers.WP.Proof.HigherOrder.V5ActualCanonicalG1

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The critical candidate is the prescribed actual endpoint value. Only
continuity of the already proved actual canonical family is reused here;
the new Gaussian G1 bound was independently proved on this same D. -/
lemma gaussian_actual_extracted_critical (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (n : ℕ) :
    gaussianExtractedCandidate L D n y₀=(criticalExtractedCoefficient P p n:ℂ) := by
  obtain ⟨C,B,c,H,_hC,_hB,_hc,_hH,hExt,_hZero,_hRemainder,_hOptimal⟩ := actual_canonical_expansion P p hp
  obtain ⟨ΩA,A,_hΩA,hcover,hAa,hAr,_hAb⟩ := hExt
  have hlow : densityY ν < y₀ := (densityY_spec ν hν.le).1.2
  have hYD : (y₀:ℂ) ∈ D.domain := D.covers_segment y₀ ⟨hlow.le,le_rfl⟩
  have ht1 : Tendsto (fun Y : ℝ => gaussianExtractedCandidate L D n Y) (𝓝[<] y₀)
      (𝓝 (gaussianExtractedCandidate L D n y₀)) :=
    ((gaussian_extracted_candidate_analytic p Ω U S Bc Yc ν D L hT n _ hYD).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun Y : ℝ => A n Y) (𝓝[<] y₀) (𝓝 (A n y₀)) :=
    ((hAa n _ (hcover y₀ ⟨y₀_pos.le,le_rfl⟩)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun Y : ℝ => gaussianExtractedCandidate L D n Y)=ᶠ[𝓝[<] y₀] (fun Y : ℝ => A n Y) := by
    filter_upwards [(eventually_gt_nhds hlow).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y hYlow hYhigh
    have hY : Y ∈ Ico (densityY ν) y₀ := ⟨hYlow.le,hYhigh⟩
    have hYpos : 0 < Y := (gaussian_positive_density_parameter ν hν).trans hYlow
    rw [gaussian_actual_extracted_physical P p hp Ω U L S Bc Yc Cfe Bfe ν hfamily hsource hν D hgeo Y hY n,
      hAr n Y ⟨hYpos.le,hYhigh.le⟩]
    simp only [extractedCoefficient,ite_eq_right hYpos.ne',ite_eq_right hY.2.ne]
  have hvalue := tendsto_nhds_unique (ht1.congr' heq) ht2
  rw [hvalue,hAr n y₀ ⟨y₀_pos.le,le_rfl⟩]
  simp [extractedCoefficient,y₀_pos.ne']

end WP.HigherOrder.V5
