import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactEisensteinParameter
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEnergyEvenDensity

/-! The original compact-source Plancherel measure in the literal full
critical-line normalization, together with its actual point projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

attribute [local instance] Measure.Subtype.measureSpace

/-- The original full scalar spectral measure has the exact (1/(4π))
Eisenstein normalization and the actual orthogonal point component. -/
theorem exists_original_compact_full_line_plancherel_measure
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q→ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g) (hK : HasCompactSupport g) :
    let A := laplacian Γ hG
    let v := hg.2.toLp g
    ∃ (ν : Measure ℝ) (B : Set ℝ) (w : B→ActualPDE.L2Space Γ),
      IsFiniteMeasure ν ∧ ν.real univ=‖v‖^2 ∧ B.Countable ∧
      (∀ z : ℂ, z.im≠0 →
        ⟪v,partialResolvent A z v⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν) ∧
      (∀ x : B, w x∈eigenspace A x ∧ ∀ e∈eigenspace A x, ⟪e,v-w x⟫_ℂ=0) ∧
      ν = Measure.map criticalSpectralEnergy
          ((volume : Measure ℝ).withDensity
            (fun r => ENNReal.ofReal (originalCompactEisensteinParameterMass Γ C E g r/(4*Real.pi))))+
        Measure.sum (fun x : B => ENNReal.ofReal (‖w x‖^2) • Measure.dirac x.val) := by
  classical
  dsimp only
  obtain ⟨ν,U,B,w,hν,hMass,hU,hAbove,hExc,hBC,hRes,hAt,hD⟩ :=
    exists_original_compact_spectral_decomposition Γ C hG hArea E hE g hg hK
  let Qm := originalCompactEisensteinParameterMass Γ C E g
  let d (x : ℝ) := ENNReal.ofReal (originalCompactEisensteinEnergyDensity Γ C E g x)
  let q (r : ℝ) := ENNReal.ofReal (Qm r/(4*Real.pi))
  obtain ⟨hQC,hEven⟩ := original_compact_Eisenstein_parameter_mass_regular Γ C hG hArea E hE g hg hK
  have hq : Measurable q := ((hQC.div_const _).measurable.ennreal_ofReal)
  have hqE : ∀ᵐ r : ℝ, q (-r)=q r := hEven.mono fun r h => by simp only [q,Qm,h]
  have hJac (r : ℝ) (hr : 0<r) :
      ENNReal.ofReal (2*r)*d (criticalSpectralEnergy r)=2*q r := by
    have hS : Real.sqrt (criticalSpectralEnergy r-1/4)=r := by
      rw [show criticalSpectralEnergy r-1/4=r^2 by unfold criticalSpectralEnergy; ring,Real.sqrt_sq hr.le]
    have hD : originalCompactEisensteinEnergyDensity Γ C E g (criticalSpectralEnergy r)=
        Qm r/(4*Real.pi*r) := by
      simp only [originalCompactEisensteinEnergyDensity,hS,critical_parameter_of_spectral_energy hr,Qm,
        originalCompactEisensteinParameterMass]
    simp only [d,hD,q]
    rw [←ENNReal.ofReal_mul (by positivity : 0≤2*r),←ENNReal.ofReal_ofNat (n:=2),
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    field_simp [hr.ne',Real.pi_ne_zero]
  have hTransport :=
    critical_energy_weighted_measure_transport U hU.measurableSet hAbove hExc d (fun r => 2*q r) hJac
  have hFull := critical_energy_measure_of_even_density q hq hqE
  exact ⟨ν,B,w,hν,hMass,hBC,hRes,hAt,hD.trans (congrArg (fun N : Measure ℝ =>
    N + Measure.sum (fun x : B => ENNReal.ofReal (‖w x‖^2) • Measure.dirac x.val))
      (hTransport.trans hFull))⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
