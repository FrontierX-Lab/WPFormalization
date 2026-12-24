import Papers.WP.Proof.Spectral.Cusps.ShortPantsEvenOddForm
import Papers.WP.Proof.Spectral.Cusps.ShortPantsCanonicalOddCutoff

/-! Exact L² orthogonality and weak form homogeneity for the physical
even and odd short-pants trial plane. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Opposite parity gives zero L² inner product on the actual
measure-preserving reflection, for any actual representatives. -/
theorem actual_even_odd_inner_zero
    (σ : OrbitSurface Γ ≃ᵢ OrbitSurface Γ)
    (hMP : MeasurePreserving σ (OrbitSurface.area Γ) (OrbitSurface.area Γ))
    (u v : OrbitSurface Γ → ℂ)
    (hu : MemLp u 2 (OrbitSurface.area Γ)) (hv : MemLp v 2 (OrbitSurface.area Γ))
    (hEven : ∀ x, u (σ x) = u x) (hOdd : ∀ x, v (σ x) = -v x) :
    inner ℂ (hu.toLp u) (hv.toLp v) = 0 := by
  rw [L2.inner_def]
  have hae : (fun x => inner ℂ ((hu.toLp u) x) ((hv.toLp v) x)) =ᵐ[OrbitSurface.area Γ]
      fun x => inner ℂ (u x) (v x) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [integral_congr_ae hae]
  let I := ∫ x, inner ℂ (u x) (v x) ∂OrbitSurface.area Γ
  have h := hMP.integral_comp σ.toHomeomorph.measurableEmbedding
    (fun x => inner ℂ (u x) (v x))
  change (∫ x, inner ℂ (u (σ x)) (v (σ x)) ∂OrbitSurface.area Γ) = I at h
  simp only [hEven,hOdd,inner_neg_right,integral_neg] at h
  have hz : I + I = 0 := calc
    _ = I + -I := congrArg (fun z => I + z) h.symm
    _ = 0 := add_neg_cancel I
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Scalar multiplication of the actual weak gradient uses precisely the
same coefficient in both coordinates. -/
theorem actual_smul_isWeakGradient {u : OrbitSurface Γ → ℂ} {gx gy : Plane → ℂ}
    (hu : IsWeakGradient Γ u gx gy) (c : ℂ) :
    IsWeakGradient Γ (c • u) (c • gx) (c • gy) := by
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  apply weakGradientOn_congr_function hU.measurableSet ?_ (weak_gradient_smul c hu)
  intro p hp
  have hy : 0 < p.2 := hp
  simp only [planeLift,WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift,
    dite_eq_left hy, Pi.smul_apply]

/-- The literal weak form scales by the squared norm of a complex
coefficient. This also covers a zero coefficient without division. -/
theorem actual_weakEnergy_smul {u : OrbitSurface Γ → ℂ} {gx gy : Plane → ℂ}
    (hu : IsWeakGradient Γ u gx gy) (c : ℂ) :
    weakEnergy Γ (c • u) = ENNReal.ofReal (‖c‖ ^ 2) * weakEnergy Γ u := by
  rw [weakEnergy_eq_gradientEnergy Γ (actual_smul_isWeakGradient Γ hu c),
    weakEnergy_eq_gradientEnergy Γ hu]
  unfold gradientEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.smul_apply, norm_smul]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply congrArg ENNReal.ofReal
    ring

end WP.V5.Spectral.ShortPantsResidual
