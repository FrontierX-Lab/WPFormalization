import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalPeriodicMeridianGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Transverse original cyclic angles supply the actual side change at a physical polar meridian. -/

noncomputable section
set_option autoImplicit false
open Function Set Schoenflies
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private def polarMeridianPair (c : Circle) : ℂ ≃ₜ ℝ × ℝ :=
  let rotation : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z * (↑(c⁻¹) : ℂ)
      invFun := fun z => z * (↑c : ℂ)
      left_inv := fun z => by
        change z * (↑(c⁻¹) : ℂ) * ↑c = z
        have h : (↑(c⁻¹ * c) : ℂ) = 1 := by rw [inv_mul_cancel,Circle.coe_one]
        rw [mul_assoc,← Circle.coe_mul,h]; exact mul_one z
      right_inv := fun z => by
        change z * (↑c : ℂ) * ↑(c⁻¹) = z
        have h : (↑(c * c⁻¹) : ℂ) = 1 := by rw [mul_inv_cancel,Circle.coe_one]
        rw [mul_assoc,← Circle.coe_mul,h,mul_one]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  rotation.trans (Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ))

private theorem polarMeridianPair_scaled (L : ℝ) (hL : L ≠ 0) (s a r : ℝ) :
    let c := AddCircle.homeomorphCircle hL (s : AddCircle L)
    let α := 2 * Real.pi / L * (a - s)
    polarMeridianPair c (Real.exp r • (AddCircle.homeomorphCircle hL (a : AddCircle L) : ℂ)) =
      (Real.exp r * Real.sin α, Real.exp r * Real.cos α) := by
  let c := AddCircle.homeomorphCircle hL (s : AddCircle L)
  let α := 2 * Real.pi / L * (a - s)
  let w : ℂ := Real.exp r • (AddCircle.homeomorphCircle hL (a : AddCircle L) : ℂ)
  have hw : w * (↑(c⁻¹) : ℂ) = Real.exp r • (Circle.exp α : ℂ) := by
    change (Real.exp r • (AddCircle.homeomorphCircle hL (a : AddCircle L) : ℂ)) *
      (↑(c⁻¹) : ℂ) = _
    rw [smul_mul_assoc,← Circle.coe_mul]
    congr 2
    dsimp only [c,α]
    rw [AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk,AddCircle.toCircle_apply_mk, mul_sub, Circle.exp_sub]
    exact (div_eq_mul_inv (Circle.exp (2 * Real.pi / L * a)) (Circle.exp (2 * Real.pi / L * s))).symm
  change ((w * (↑(c⁻¹) : ℂ)).im,(w * (↑(c⁻¹) : ℂ)).re) =
    (Real.exp r * Real.sin α, Real.exp r * Real.cos α)
  have hZ : (Circle.exp α : ℂ) = (Real.cos α : ℂ) + (Real.sin α : ℂ)*Complex.I := by
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I]
  rw [hw,hZ]
  apply Prod.ext
  · simp only [Complex.smul_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero,zero_add,smul_eq_mul]
  · simp only [Complex.smul_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_zero,mul_one,sub_self,add_zero,smul_eq_mul]

/-- A rendered cyclic meridian has opposite local sides at each genuine
original contact at which its real angular lift is regular. -/
theorem meridian_switches_of_original_cyclic_polar_expression
    (f q : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (hJ : IsJordanCurve (range f))
    (L : ℝ) (hL : L ≠ 0) (s : ℝ) (ρ θ r : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hr : Continuous r) (hMono : StrictMono r ∨ StrictAnti r)
    (hF : ∀ t, f t = WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
      (Real.exp (ρ t) • (AddCircle.homeomorphCircle hL (θ t : AddCircle L) : ℂ)))
    (hQ : ∀ t, q t = WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
      (Real.exp (r t) • (AddCircle.homeomorphCircle hL (s : AddCircle L) : ℂ)))
    (hRegular : ∀ (t : ℝ) (n : ℤ), θ t = s + (n : ℝ)*L → deriv θ t ≠ 0) :
    MeridianSwitchesOriginalJordan q (range f) := by
  let P := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  let c := AddCircle.homeomorphCircle hL (s : AddCircle L)
  let E := P.symm.trans (polarMeridianPair c)
  let α (t : ℝ) := 2 * Real.pi / L * (θ t - s)
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (hθ.sub contDiff_const)
  have hF' (t : ℝ) : E (f t) = (Real.exp (ρ t)*Real.sin (α t),Real.exp (ρ t)*Real.cos (α t)) := by
    change polarMeridianPair c (P.symm (f t)) = _
    rw [hF,P.symm_apply_apply]
    exact polarMeridianPair_scaled L hL s (θ t) (ρ t)
  have hQ' (t : ℝ) : E (q t) = (0,Real.exp (r t)) := by
    change polarMeridianPair c (P.symm (q t)) = _
    rw [hQ,P.symm_apply_apply]
    have h := polarMeridianPair_scaled L hL s s (r t)
    simpa [c] using h
  refine meridian_switches_original_polar_contour f q hf hp hSimple hJ E ρ α r hρ hα hr hMono hF' hQ' ?_
  intro t hsin hcos
  have hsq : Real.cos (α t)^2 = 1 := by simpa [hsin] using Real.sin_sq_add_cos_sq (α t)
  have hz : (Real.cos (α t)-1)*(Real.cos (α t)+1)=0 := by nlinarith only [hsq]
  have hOne : Real.cos (α t)=1 := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith)))
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff (α t)).mp hOne
  have hEq : θ t = s + (n : ℝ)*L := by
    unfold α at hn
    have hMul := congrArg (fun v : ℝ => v * L) hn
    field_simp [hL] at hMul
    linarith only [hMul]
  have hD := (((hθ.differentiable (by simp) t).hasDerivAt.sub_const s).const_mul (2*Real.pi/L)).deriv
  change deriv (fun x => 2*Real.pi/L*(θ x-s)) t ≠ 0
  rw [hD]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hL) (hRegular t n hEq)


end WP.Spectral.RelativeGeodesic
