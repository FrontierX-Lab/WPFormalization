import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndWorldIntegralTransfer
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! The actual end observation of a small mode has the same squared
mass on its measured cyclic cover and on the original fundamental domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving.ActualOperator
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- A literal original end observation counts exactly its original
squared partition mass in the actual spectral pole. -/
theorem actual_end_observed_mode_norm_sq
    (H Γ : Subgroup SL(2, ℝ)) (hHΓ : H ≤ Γ)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (V : Set ℍ) (hOpen : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ OrbitSurface.projection Γ '' V)
    (u : OrbitSurface Γ → ℂ) (v : Lp ℂ 2 (OrbitSurface.area H))
    (g : OrbitSurface H → ℂ) (hg : v =ᵐ[OrbitSurface.area H] g)
    (hOff : ∀ q ∉ OrbitSurface.projection H '' V, g q = 0)
    (hRead : ∀ x ∈ V, g (OrbitSurface.projection H x) =
      (J (OrbitSurface.projection Γ x) : ℂ) * u (OrbitSurface.projection Γ x)) :
    ‖v‖ ^ 2 = ∫ x in OrbitSurface.fundamentalDomain Γ,
      J (OrbitSurface.projection Γ x) ^ 2 * ‖u (OrbitSurface.projection Γ x)‖ ^ 2 := by
  let π := OrbitSurface.projection Γ
  let μ := OrbitSurface.area H
  let M (q : OrbitSurface H) : ℂ := ((‖g q‖ ^ 2 : ℝ) : ℂ)
  let F (x : ℍ) : ℂ := ((J (π x) ^ 2 * ‖u (π x)‖ ^ 2 : ℝ) : ℂ)
  have hg₂ : MemLp g 2 μ := (memLp_congr_ae hg).mp (Lp.memLp v)
  have hM : Integrable M μ := ((hg₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))).ofReal
  have hMOff (q : OrbitSurface H) (hq : q ∉ OrbitSurface.projection H '' V) : M q = 0 := by
    simp only [M,hOff q hq,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Complex.ofReal_zero]
  have hFOff (x : ℍ) (hx : π x ∉ π '' V) : F x = 0 := by
    have hxJ : J (π x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hJ h))
    simp [F,hxJ]
  have hFRead (x : ℍ) (hx : x ∈ V) (y : ℍ) (h : π x = π y) :
      F y = M (OrbitSurface.projection H x) := by
    simp only [F,M,hRead x hx,← h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rfl
  obtain ⟨_,hMass⟩ := actual_end_world_integral_of_cyclic_projection H Γ hHΓ V hOpen hSat hFibre
    M F hM hMOff hFOff hFRead
  have hActual : hg₂.toLp g = v := by
    apply Lp.ext
    exact hg₂.coeFn_toLp.trans hg.symm
  have hNorm : ‖v‖ ^ 2 = ∫ q, ‖g q‖ ^ 2 ∂μ := by
    rw [← hActual]
    exact complexLp_norm_sq_eq_integral hg₂
  have hR := congrArg Complex.re hMass
  simp only [F,M,integral_complex_ofReal,Complex.ofReal_re] at hR
  exact hNorm.trans hR.symm

end WP.V5.Spectral.SchulzeExact
