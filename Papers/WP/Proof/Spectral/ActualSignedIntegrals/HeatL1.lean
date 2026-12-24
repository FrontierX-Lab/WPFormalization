import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Push

/-! OWN noncompact exponential-test L1 for both ACTUAL positive/negative
pieces. This uses the exact classical heat integrabilities, not an Area bound. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Stage1.RegularizedHeat.Classical

def heatTest (z : ℂ) (lam : ℝ) : ℂ:=Complex.exp (-z*(lam:ℂ))

lemma heatTest_continuous (z : ℂ) : Continuous (heatTest z) := by
  unfold heatTest
  fun_prop

lemma heatTest_energy (z : ℂ) (r : ℝ) :
    heatTest z (spectralEnergy r)=Complex.exp (-z*((1/4:ℂ)+(r:ℂ)^2)) := by
  unfold heatTest spectralEnergy
  push_cast
  rfl

lemma positive_part_integrable (d : ℝ→ℝ) (hd : Continuous d)
    (H : ℝ→ℂ) (hH : Continuous H) (hI : Integrable (fun r=>d r • H r)) :
    Integrable (fun r=>max (d r) 0 • H r) := by
  apply hI.norm.mono' ((hd.max continuous_const).smul hH).stronglyMeasurable.aestronglyMeasurable
  filter_upwards [] with r
  change ‖max (d r) 0 • H r‖≤‖d r • H r‖
  rw [norm_smul,norm_smul]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)

theorem actual_density_heat_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    Integrable (fun r=>actualContinuousDensity Γ C E r • heatTest z (spectralEnergy r)) := by
  have hs:=(actual_selberg_heat Γ C E hG) hE hf z hz
  have hc:=((hs.2.1).const_mul (-(1/(4*(Real.pi:ℂ))))).add
    ((hs.2.2.1).const_mul ((C.count:ℂ)/(2*(Real.pi:ℂ))))
  apply hc.congr
  filter_upwards [] with r
  change _ = (actualContinuousDensity Γ C E r:ℂ)*heatTest z (spectralEnergy r)
  rw [actualContinuousDensity_complex Γ C E hE hf r,heatTest_energy]
  dsimp only [Pi.add_apply]
  ring

/-- Includes the complete point spectrum and the exact threshold atom.
Only finite sample L1 is asserted; no uniform short-orbit or phase bound. -/
theorem actual_pair_heat_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (z : ℂ) (hz : 0<z.re) :
    Integrable (heatTest z) (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure ∧
      Integrable (heatTest z) (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure := by
  let d:=actualContinuousDensity Γ C E
  let hc:=actualContinuousDensity_continuous Γ C E hE hf
  let H:=fun r=>heatTest z (spectralEnergy r)
  have hH:Continuous H:=(heatTest_continuous z).comp spectralEnergy_continuous
  have hd:Integrable (fun r=>d r • H r):=actual_density_heat_integrable Γ C E hG hE hf z hz
  have hp:Integrable (fun r=>max (d r) 0 • H r):=positive_part_integrable d hc H hH hd
  have hn0:Integrable (fun r=>(-d r) • H r) := by
    apply hd.neg.congr
    filter_upwards [] with r
    exact (neg_smul (d r) (H r)).symm
  have hn:Integrable (fun r=>max (-d r) 0 • H r):=
    positive_part_integrable (fun r=>-d r) hc.neg H hH hn0
  have hpM:Integrable (heatTest z) (densityEnergyRadon (fun r=>max (d r) 0)
      (hc.max continuous_const)).toMeasure:=
    (densityEnergy_integrable_iff _ _ (fun r=>le_max_right _ _) _ (heatTest_continuous z)).mpr hp
  have hnM:Integrable (heatTest z) (densityEnergyRadon (fun r=>max (-d r) 0)
      (hc.neg.max continuous_const)).toMeasure:=
    (densityEnergy_integrable_iff _ _ (fun r=>le_max_right _ _) _ (heatTest_continuous z)).mpr hn
  have hpoint:Integrable (heatTest z)
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)):=
    ((actual_selberg_heat Γ C E hG) hE hf z hz).1
  have hatom:Integrable (heatTest z) ((Real.toNNReal (-actualThreshold Γ C E)) •
      Measure.dirac (1/4:ℝ)):=
    (integrable_dirac (by simp)).smul_measure_nnreal
  exact ⟨hpoint.add_measure hpM,hnM.add_measure hatom⟩

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
