import Papers.WP.Proof.HigherOrder.V5GivenSourcePoissonBounds
import Papers.WP.Proof.HigherOrder.PhaseFamilyModel
import Papers.WP.Proof.HigherOrder.OriginPoissonNormalization

set_option maxHeartbeats 1700000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- Exact finite-J identity for the given global source and its prescribed
Poisson coordinates, including the zero coefficient. -/
lemma given_source_poisson_coefficient (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe R rsrc : ℝ) (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hord : OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc)
    (g k : ℕ) (κ : ℝ) (hh : 0 < (complexity g p:ℝ))
    (hν : (k:ℝ)/(complexity g p:ℝ) < R) :
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
      (markedModel g p 0/Real.pi:ℂ)*
        Complex.exp (((complexity g p:ℝ):ℂ)*(S (xν ((k:ℝ)/(complexity g p:ℝ)))-(k:ℝ)/(complexity g p:ℝ)+
          (((k:ℝ)/(complexity g p:ℝ):ℝ):ℂ)*Complex.log (Qν ((k:ℝ)/(complexity g p:ℝ)))))*
        ((complexity g p:ℝ):ℂ)^k/(k.factorial:ℂ)*
        poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) ⌊κ*(complexity g p:ℝ)⌋₊ (complexity g p:ℝ) k := by
  obtain ⟨ρ,hρ,_hρx,_hρU,_hYeq,hAa,_hAb,_hAr⟩ := given_source_origin_amplitudes P p Ω U L S Bc Yc Cfe Bfe hfamily hsource
  obtain ⟨hR,hrs,_hrx,hSa,_hBa,_hxa,_hQa,_hZa,hqa,_hS0,_hSd,_hB0,_hx0,_hxd,_hQ0,_hreal,_haxis,hphase⟩ := hord
  have hS : AnalyticAt ℂ S 0 := hSa 0 (by simpa only [Metric.mem_ball,dist_zero_right,norm_zero] using hrs)
  have hH : ∀ s, AnalyticAt ℂ (originMarkedAmplitude P p s Bc L) 0 := fun s => hAa s 0
    (by simpa only [Metric.mem_ball,dist_zero_right,norm_zero] using hρ)
  have hν0 : 0 ≤ (k:ℝ)/(complexity g p:ℝ) := div_nonneg (Nat.cast_nonneg _) hh.le
  have hνR : ‖(k:ℂ)/((complexity g p:ℝ):ℂ)‖ < R := by
    simpa only [←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hν0] using hν
  have hc := phaseFamilyModel_coefficient S xν Qν Z (fun v => phaseQuotient Z v.1 v.2)
    R hR hS hqa (fun u ν hu hv => ⟨rfl,hphase u ν hu hv⟩)
    (fun s => originMarkedAmplitude P p s Bc L) hH (complexity g p:ℝ) hh k ⌊κ*(complexity g p:ℝ)⌋₊ hνR
  rw [source_finite_model_normalized_coefficient P g p k Ω U L S Bc Yc κ hsource,
    normalizedFiniteMarkedModel_eq_phaseFamilyModel,hc]
  have hf : (fun s => originPoissonAmplitude P p s Bc L Z) =
      (fun s => phaseAmplitude Z (originMarkedAmplitude P p s Bc L)) := rfl
  rw [hf]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  ring

end WP.HigherOrder.V5
