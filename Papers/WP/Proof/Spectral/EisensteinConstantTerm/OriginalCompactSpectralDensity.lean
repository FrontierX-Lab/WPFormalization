import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactScalarResolventJump
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEnergyJumpDensity
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralRegularMeasure
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralEnergyAtoms

/-! The regular continuous spectral measure of a compact source on the
original quotient has the normalized actual Eisenstein density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.FunnelModes WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Spectral.OperatorFormCore ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

attribute [local instance] Measure.Subtype.measureSpace

/-- The density of the actual Eisenstein coefficients for the original
real Laplacian energy coordinate. -/
def originalCompactEisensteinEnergyDensity
    (E : Fin C.count → ℂ → Q → ℂ) (g : Q→ℂ) (x : ℝ) : ℝ :=
  (∑ i, Complex.normSq (∫ p, conj (g p)*E i (criticalEnergyParameter x) p ∂μ)) /
    (4*Real.pi*Real.sqrt (x-1/4))

/-- The original normalized compact-source scalar spectral measure
is the literal Eisenstein density on all regular energies above (1/4).
The omitted set is countable and every nonreal diagonal resolvent is
represented by this same measure. -/
theorem exists_original_compact_spectral_density
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    {T₀ T Y : ℝ} (hY₀ : 0<T₀) (hT₀ : ∀ i, C.height i≤T₀) (hT : T₀<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0)
    (hCut : ∀ i p, g p=0 ∨ ∀ s, originalIncomingCuspWave Γ C i s T p=0) :
    let A := laplacian Γ hG
    let v := hg.2.toLp g
    ∃ (ν : Measure ℝ) (U : Set ℝ), IsFiniteMeasure ν ∧ ν.real univ=‖v‖^2 ∧
      ν (Iio 0)=0 ∧ ν (realSpectrum A)ᶜ=0 ∧ IsOpen U ∧
      U⊆Ioi (1/4:ℝ) ∧ (Ioi (1/4:ℝ) \ U).Countable ∧
      (∀ z : ℂ, z.im≠0 →
        ⟪v,partialResolvent A z v⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν) ∧
      (∀ x : ℝ, 0≤x → ∃ w∈eigenspace A x,
        (∀ e∈eigenspace A x, ⟪e,v-w⟫_ℂ=0) ∧ ν.real {x}=‖w‖^2) ∧
      Measure.comap ((↑) : U→ℝ) ν =
        (volume : Measure U).withDensity
          (fun x => ENNReal.ofReal (originalCompactEisensteinEnergyDensity Γ C E g x)) := by
  classical
  dsimp only
  let A := laplacian Γ hG
  let v := hg.2.toLp g
  obtain ⟨R,hRRight,hRLeft,hR,hSpec⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A
    (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) (laplacian_nonnegative Γ hG)
  obtain ⟨ν,hν,hMass,hNonneg,hSupport,hRep,hAt⟩ :=
    exists_diagonal_energy_spectral_measure_with_atoms A R hR hRRight hRLeft hSpec v
  let _ : IsFiniteMeasure ν := hν
  have hRes (z : ℂ) (hz : z.im≠0) :
      ⟪v,partialResolvent A z v⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν :=
    hRep z hz (actual_laplacian_has_nonreal_resolvent Γ hG z hz)
  obtain ⟨F,S,_,hS,_,hSC,hA,hRight,hJump⟩ :=
    exists_original_compact_scalar_resolvent_jump Γ C hG hArea E hE g hg
      hY₀ hT₀ hT hYT hY hDeep hOut hCut
  let b := criticalEnergyParameter
  let U := {x : ℝ | 1/4<x ∧ b x∉S ∧ conj (b x)∉S}
  obtain ⟨hU,hUC⟩ := critical_regular_energy_open_countable_complement S hS hSC
  have hStieltjes (s₀ : ℂ) : ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      F s=∫ t : ℝ, ((t:ℂ)-s*(1-s))⁻¹ ∂ν := by
    filter_upwards [hRight s₀] with s hs hRe hIm
    have hZ : (s*(1-s)).im≠0 := by
      rw [Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.one_im,Complex.one_re,zero_sub,
        show s.re * -s.im+s.im*(1-s.re)=(1-2*s.re)*s.im by ring]
      exact mul_ne_zero (by linarith) hIm
    exact (hs hRe hIm).trans (hRes _ hZ)
  refine ⟨ν,U,hν,hMass,hNonneg,hSupport,hU,fun x hx => hx.1,hUC,hRes,hAt,?_⟩
  apply scalar_spectral_measure_regular_density ν F hStieltjes U hU
  · intro x hx
    exact ⟨hx.1,(hA _ hx.2.1).continuousAt,(hA _ hx.2.2).continuousAt⟩
  · intro x hx
    have hi : (b x).im≠0 := by
      rw [critical_energy_parameter_im hx.1]
      exact (Real.sqrt_pos.mpr (sub_pos.mpr hx.1)).ne'
    have hj := hJump (b x) (critical_energy_parameter_has_critical_real_part hx.1) hi hx.2.1
      (by rw [←critical_energy_parameter_reflected hx.1]; exact hx.2.2)
    rw [←Complex.ofReal_sum] at hj
    exact (critical_jump_normalized_energy_density F hx.1 hj).symm
  · intro x hx
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (by positivity)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
