import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventTail
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightZeroMeanAtlas
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ResolventPairing
import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalCuspForcePairing
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification

/-! The outgoing coefficients of the original nonreal compact-source
resolvent are the actual Eisenstein pairings with the precise Green factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate InnerProductSpace ContDiff ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open ActualOperator PartialSpectral WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinResidue

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- Read the exact outgoing coefficient in the original height variable
from its logarithmic cusp normalization. -/
theorem original_outgoing_horocycle_mean_of_log_mode
    (u : Q → ℂ) (j : Fin C.count) (s B : ℂ) (Y : ℝ) (hY : 0<Y)
    (hMode : ∀ r : ℝ, 0 < r → actualRadialCoefficient
      (actualLogCuspPullback Γ u (C.scaling j) Y hY) 0 r = B*Complex.exp ((1-s)*(r : ℂ)))
    (y : ℝ) (hy : Y<y) :
    (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t ⟨y,hY.trans hy⟩)) =
      (B/(Y:ℂ)^(1-s))*(y:ℂ)^(1-s) := by
  let r := Real.log (y/Y)
  have hr : 0<r := Real.log_pos ((lt_div_iff₀ hY).mpr (by simpa using hy))
  have hp : 0<y := hY.trans hy
  have hYr : Y*Real.exp r=y := by
    rw [Real.exp_log (div_pos hp hY),mul_div_cancel₀ _ hY.ne']
  have hMean := original_horocycle_integral_eq_log_mode Γ C u j hY r
  rw [hYr,hMode r hr] at hMean
  simp only [Cusps.pullback,dite_eq_left hp,Cusps.horocycleMeasure] at hMean
  have hPow : (y:ℂ)^(1-s) = (Y : ℂ)^(1-s)*Complex.exp ((1-s)*(r : ℂ)) := by
    have hExp : (Real.exp r : ℂ)^(1-s) = Complex.exp ((1-s)*(r : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm]
    rw [←hYr,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hY.le (Real.exp_pos _).le,hExp]
  have hNZ : (Y:ℂ)^(1-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  rw [hMean,hPow,←mul_assoc,div_mul_cancel₀ _ hNZ]

/-- The actual outgoing Green coefficient is the pairing of the supplied
compact source with the original, normalized Eisenstein section. -/
theorem original_compact_resolvent_outgoing_coefficient_eq_eisenstein_pairing
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : MemLp g 2 μ) (j : Fin C.count)
    (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0)
    {T₀ T : ℝ} (hT₀ : C.height j≤T₀) (hT : T₀<T)
    (hSupport : ∀ x : Q, conj (originalIncomingCuspWave Γ C j (conj s) T x)*g x=0)
    (u : Q → ℂ) (hu : Continuous u)
    (hU : u=ᵐ[μ] (partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.toLp g) : Q→ℂ))
    (β : ℂ)
    (hMean : ∀ (y : ℝ) (hy : T₀<y),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t
        ⟨y,(C.height_pos j).trans (hT₀.trans_lt hy)⟩)) = β*(y:ℂ)^(1-s)) :
    (∫ x,conj (E j (conj s) x)*g x ∂μ) = (2*s-1)*β := by
  let A := laplacian Γ hG
  let z := s*(1-s)
  let g₀ := hg.toLp g
  let U := partialResolvent A z g₀
  let e := E j (conj s)
  let b := originalIncomingCuspWave Γ C j (conj s) T
  have hT' : C.height j<T := hT₀.trans_lt hT
  have hZIm : z.im=(1-2*s.re)*s.im := by
    simp only [z,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  have hZ : z.im≠0 := hZIm ▸ mul_ne_zero (by linarith) hIm
  have hZ' : (conj z).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using hZ
  have hR := actual_laplacian_has_nonreal_resolvent Γ hG z hZ
  have hR' := actual_laplacian_has_nonreal_resolvent Γ hG (conj z) hZ'
  have hConj : conj s*(1-conj s)=conj z := by simp [z]
  have hS : 1/2<(conj s).re := by simpa only [Complex.conj_re] using hs
  have hI : (conj s).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using hIm
  obtain ⟨F,hF,hForce⟩ := exists_entire_actual_cusp_force Γ C j hArea hT'
  let f := F (conj s)
  obtain ⟨heSmooth,heP,heLp⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea
    (conj s) hS hI hT'
  have heR : heLp.toLp (e-b) = -partialResolvent A (conj z) f := by
    simpa only [hConj] using actual_resolvent_remainder_eq_of_smooth Γ C j hG hT' (conj s)
      (hConj.symm ▸ hR') f (hForce (conj s)) e heSmooth heP heLp
  have hInt : (∫ x,conj (e x)*g x ∂μ) = ⟪heLp.toLp (e-b),g₀⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heLp.coeFn_toLp,hg.coeFn_toLp] with x he hgx
    rw [hgx,he,RCLike.inner_apply]
    change conj (e x)*g x = g x*conj (e x-b x)
    rw [map_sub,mul_sub,mul_comm (g x) (conj (b x)),hSupport x,sub_zero,mul_comm]
  have hPair : ⟪U,f⟫_ℂ = -(2*conj s-1) * conj β := by
    apply original_complex_physical_cusp_force_inner Γ C j (conj s) hT₀ hT U f u hu hU
      (hForce (conj s)) β
    intro y hy
    simpa only [Complex.conj_conj] using hMean y hy
  have hPair' : ⟪f,U⟫_ℂ = -(2*s-1)*β := by
    simpa only [inner_conj_symm,map_neg,map_mul,map_sub,map_one,map_ofNat,Complex.conj_conj]
      using congrArg conj hPair
  rw [hInt,heR,inner_neg_left,partialResolvent_inner_conj A (laplacian_selfAdjoint Γ hG) z hR hR']
  change -⟪f,U⟫_ℂ = _
  rw [hPair']
  ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
