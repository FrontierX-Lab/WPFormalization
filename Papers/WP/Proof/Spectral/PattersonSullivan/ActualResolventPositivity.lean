import Papers.WP.Proof.Spectral.PattersonSullivan.ActualResolventModulus
import Papers.WP.Proof.Spectral.OriginalRayleigh.DomainEnergy

/-! A sub-bottom resolvent vector of the actual graph is nonnegative
for nonnegative forcing, by strict convexity of the same closed form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.PattersonSullivan
open WP.Analysis
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Spectral.OperatorFormCore
open WP.V5.DenseSpectral.ActualDualEnergy

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

private theorem inner_modulus_nonnegative_forcing_ge (u f : ActualOperator.H G)
    (hf : ∀ᵐ q ∂OrbitSurface.area G, (f q).im = 0 ∧ 0 ≤ (f q).re) :
    (inner ℂ u f).re ≤ (inner ℂ (actualLpModulus G u) f).re := by
  let m := actualLpModulus G u
  change (inner ℂ u f).re ≤ (inner ℂ m f).re
  have hRe (v : ActualOperator.H G) :
      (∫ q, inner ℂ (v q) (f q) ∂OrbitSurface.area G).re =
        ∫ q, (inner ℂ (v q) (f q)).re ∂OrbitSurface.area G :=
    (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) v f)).symm
  rw [L2.inner_def,L2.inner_def,hRe u,hRe m]
  have hInt (v : ActualOperator.H G) :
      Integrable (fun q => (inner ℂ (v q) (f q)).re) (OrbitSurface.area G) :=
    (L2.integrable_inner (𝕜 := ℂ) v f).re
  apply integral_mono_ae (hInt u) (hInt m)
  filter_upwards [hf,actualLpModulus_ae G u] with q hq hm
  simp only [RCLike.inner_apply,show m q = modulusValue (u q) from hm,modulusValue,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    hq.1,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hq.2

theorem actual_resolvent_eq_modulus_of_nonnegative
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph G))
    (lam : ℝ)
    (hlam : lam < sInf (realSpectrum (ActualOperator.laplacian G hG)))
    (f : ActualOperator.H G)
    (hf : ∀ᵐ q ∂OrbitSurface.area G, (f q).im = 0 ∧ 0 ≤ (f q).re)
    (u : (ActualOperator.laplacian G hG).domain)
    (hu : ActualOperator.laplacian G hG u - (lam : ℂ) • (u : ActualOperator.H G) = f) :
    (u : ActualOperator.H G) = actualLpModulus G u := by
  let A := ActualOperator.laplacian G hG
  let U : ActualOperator.H G := u
  let m := actualLpModulus G U
  let E := energy G hG
  have hA := ActualOperator.laplacian_selfAdjoint G hG
  have hP := ActualOperator.laplacian_nonnegative G hG
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hEU : E U = ENNReal.ofReal (formQuadratic A u) :=
    WP.V5.Spectral.OriginalRayleigh.actual_energy_eq_domain_inner G hG hFormal hP u
  change U = m
  by_cases hU : U = 0
  · have h : ‖m‖ = ‖U‖ := norm_actualLpModulus G U
    rw [hU,norm_zero] at h
    exact hU.trans (norm_eq_zero.mp h).symm
  let : Nontrivial (ActualOperator.H G) := nontrivial_of_ne U 0 hU
  have hEUFin : E U < ⊤ := by rw [hEU]; exact ENNReal.ofReal_lt_top
  have hEm : E m ≤ E U := actual_dualEnergy_modulus_le G hG U hEUFin
  have hEmFin : E m < ⊤ := hEm.trans_lt hEUFin
  let M := (E m).toReal
  have hScore (v : A.domain) : formScore A m v ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hEmFin.ne).mp
      (le_iSup (fun w : A.domain => ENNReal.ofReal (formScore A m w)) v)
  have hTrans : E (m-U) ≤ ENNReal.ofReal (M-formScore A m u) := by
    change dualEnergy A (m-U) ≤ _
    apply iSup_le
    intro v
    apply ENNReal.ofReal_le_ofReal
    change formScore A (m-U) v ≤ M-formScore A m u
    linarith only [formScore_translate A hA m u v, hScore (u + v)]
  have hFin := hTrans.trans_lt ENNReal.ofReal_lt_top
  have hUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTrans
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hScore u))] at hUpper
  have hM : M ≤ formQuadratic A u := by
    have h := ENNReal.toReal_mono (by rw [hEU]; exact ENNReal.ofReal_ne_top) hEm
    rw [hEU,ENNReal.toReal_ofReal (show 0 ≤ formQuadratic A u from hP u)] at h
    exact h
  have hSource : (inner ℂ U f).re ≤ (inner ℂ m f).re :=
    inner_modulus_nonnegative_forcing_ge G U f hf
  have hAction : A u = (lam : ℂ) • U + f := by
    change A u - (lam : ℂ) • U = f at hu
    exact (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
  have hMass := norm_actualLpModulus G U
  have hDist := norm_sub_sq (𝕜 := ℂ) m U
  rw [show ‖m‖ = ‖U‖ from hMass] at hDist
  have hC : M-formScore A m u ≤ lam * ‖m-U‖^2 := by
    unfold formScore
    rw [hAction,inner_add_right,Complex.add_re,inner_smul_right,Complex.re_ofReal_mul]
    have hQ : formQuadratic A u = lam*‖U‖^2+(inner ℂ U f).re := by
      unfold formQuadratic
      change (inner ℂ U (A u)).re = _
      have hSelf : (inner ℂ U U).re = ‖U‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) U
      rw [hAction,inner_add_right,Complex.add_re,inner_smul_right,Complex.re_ofReal_mul,hSelf]
    change _ = ‖U‖^2-2*(inner ℂ m U).re+‖U‖^2 at hDist
    calc
      _ ≤ 2*(lam*‖U‖^2 - lam*(inner ℂ m U).re) := by linarith only [hM,hQ,hSource]
      _ = _ := by rw [hDist]; ring
  have hLower := actual_spectralBottom_mul_norm_sq_le_formEnergy G hG (m-U) hFin
  have hFinal := hLower.trans (hUpper.trans hC)
  by_contra hne
  have hp : 0 < ‖m-U‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne h.symm)))
  exact hlam.not_ge (le_of_mul_le_mul_right hFinal hp)

theorem actual_resolvent_ae_nonnegative
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph G))
    (lam : ℝ)
    (hlam : lam < sInf (realSpectrum (ActualOperator.laplacian G hG)))
    (f : ActualOperator.H G)
    (hf : ∀ᵐ q ∂OrbitSurface.area G, (f q).im = 0 ∧ 0 ≤ (f q).re)
    (u : (ActualOperator.laplacian G hG).domain)
    (hu : ActualOperator.laplacian G hG u - (lam : ℂ) • (u : ActualOperator.H G) = f) :
    ∀ᵐ q ∂OrbitSurface.area G,
      ((u : ActualOperator.H G) q).im = 0 ∧ 0 ≤ ((u : ActualOperator.H G) q).re := by
  have hEq := actual_resolvent_eq_modulus_of_nonnegative G hG lam hlam f hf u hu
  have hA := actualLpModulus_ae G (u : ActualOperator.H G)
  filter_upwards [hA] with q hq
  have h := congrArg (fun v : ActualOperator.H G => v q) hEq
  rw [h,hq]
  simp [modulusValue]

#print axioms actual_resolvent_eq_modulus_of_nonnegative
#print axioms actual_resolvent_ae_nonnegative

end WP.V5.Spectral.PattersonSullivan
