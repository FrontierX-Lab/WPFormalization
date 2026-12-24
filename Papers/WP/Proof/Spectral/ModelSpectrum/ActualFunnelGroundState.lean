import Papers.WP.Proof.Spectral.ModelSpectrum.ActualFunnelSmallSpectrum
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Papers.WP.Proof.Spectral.Classical.PantsBottomEigenvalue
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSpectralBottom

/-! OWN literal-model ground state, full multiplicity1 and unique small
spectrum. All model geometry, spectral bottom and dimension inputs are
PROVED compositions; no desired eigenvalue/count is a source field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Spectral.FunnelSmallSpectrumProof
open Set MeasureTheory WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next

variable (F : ActualFunnelFamily) (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x))

include R P pants rho in
theorem actual_funnel_ground_eigenvalue :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.IsEigenvalue (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s))
      (actualFunnelEnergy F s) := by
  let s : Waist := ⟨x 0,hx 0⟩
  exact WP.V5.Spectral.Classical.pants_bottom_eigenvalue
    (sourceParabolicAtWaist (x 0) (hx 0)) (literalWaistLift s)
    (F.discrete s) (F.free s) (F.graph s)
    (literal_source_pants_topology R P pants x hx rho) (actual_funnel_energy_bounds F s).2

include R P pants rho in
theorem actual_funnel_ground_multiplicity :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.multiplicity (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s))
      (actualFunnelEnergy F s)=1 := by
  let s : Waist := ⟨x 0,hx 0⟩
  let := F.discrete s
  let := F.free s
  apply multiplicity_eq_one _ _ (actual_funnel_ground_eigenvalue F R P pants x hx rho)
  exact (extendedDimension_mono (eigenspace_le_subquarter_span _ _
    (actual_funnel_energy_bounds F s).2.le)).trans
      (actual_funnel_small_spectrum_bound F R P pants x hx rho)

include R P pants rho in
theorem actual_funnel_small_eigenvalue_iff (lam : ℝ) (hlam : lam≤1/4) :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.IsEigenvalue (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)) lam ↔
      lam=actualFunnelEnergy F s := by
  let s : Waist := ⟨x 0,hx 0⟩
  let := F.discrete s
  let := F.free s
  constructor
  · intro he
    exact subquarter_eigenvalue_unique _ _ (actual_funnel_energy_bounds F s).2.le
      (actual_funnel_ground_eigenvalue F R P pants x hx rho)
      (actual_funnel_small_spectrum_bound F R P pants x hx rho) lam hlam he
  · rintro rfl
    exact actual_funnel_ground_eigenvalue F R P pants x hx rho

include R P pants rho in
theorem actual_funnel_model_energy_multiplicity :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.multiplicity (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s))
      (modelEnergy (x 0))=1 := by
  let s : Waist := ⟨x 0,hx 0⟩
  let := F.discrete s
  let := F.free s
  rw [←actual_funnel_spectral_bottom F s]
  exact actual_funnel_ground_multiplicity F R P pants x hx rho

include R P pants rho in
/-- Exact FULL multiplicity measure, not just the location of one eigenvalue.
The old positive-subquarter carrier deletes zero/quarter as in the source. -/
theorem actual_funnel_positive_subquarter_measure :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.positiveSubquarterMeasure
      (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s))=
        Measure.dirac (actualFunnelEnergy F s) := by
  classical
  let s : Waist := ⟨x 0,hx 0⟩
  let := F.discrete s
  let := F.free s
  let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
  let b := actualFunnelEnergy F s
  let measures := fun lam : ℝ=>if 0<lam ∧ lam<1/4 then
    PartialSpectral.multiplicity Op lam • Measure.dirac lam else 0
  have hb : 0<b ∧ b<1/4 := actual_funnel_energy_bounds F s
  have hzero (lam : ℝ) (hne : lam≠b) : measures lam=0 := by
    by_cases hl : 0<lam ∧ lam<1/4
    · have hneig : ¬PartialSpectral.IsEigenvalue Op lam := by
        intro he
        exact hne ((actual_funnel_small_eigenvalue_iff F R P pants x hx rho lam hl.2.le).mp he)
      change (if 0<lam ∧ lam<1/4 then _ else _)=0
      rw [ite_eq_left hl,multiplicity_eq_zero_of_not_eigenvalue Op lam hneig,zero_smul]
    · exact ite_eq_right hl
  ext A hA
  change Measure.sum measures A=Measure.dirac b A
  rw [Measure.sum_apply measures hA,tsum_eq_single b]
  · change ((if 0<b ∧ b<1/4 then PartialSpectral.multiplicity Op b • Measure.dirac b
      else (0 : Measure ℝ)) A)=_
    have hm : PartialSpectral.multiplicity Op b=1 :=
      actual_funnel_ground_multiplicity F R P pants x hx rho
    rw [ite_eq_left hb,hm,one_smul]
  · intro lam hne
    rw [hzero lam hne]
    rfl

end WP.V5.Spectral.FunnelSmallSpectrumProof
