import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingRadialExpression

/-! The actual normalized cusp has the same area-coordinate differential
expression as the zero-waist case of the pinching cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology UpperHalfPlane MatrixGroups InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes

private theorem second_deriv_along_real_line (F : ℂ → ℂ) (c d : ℂ) (t : ℝ)
    (hF : ContDiffAt ℝ 2 F (c + t • d)) :
    deriv (deriv (fun x : ℝ => F (c + x • d))) t =
      fderiv ℝ (fderiv ℝ F) (c + t • d) d d := by
  let L (x : ℝ) := c + x • d
  have hL (x : ℝ) : HasDerivAt L d x := by
    simpa [L] using ((hasDerivAt_id' x).smul_const d).const_add c
  have hGrad := ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hEq : deriv (F ∘ L) =ᶠ[𝓝 t] fun x => fderiv ℝ F (L x) d := by
    filter_upwards [(hL t).continuousAt.eventually (hF.eventually (by norm_num))] with x hx
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hL x)).deriv
  change deriv (deriv (F ∘ L)) t = _
  exact hEq.deriv_eq.trans (by simpa only [Function.comp_apply,map_zero,add_zero] using
    (hGrad.clm_apply (hasDerivAt_const t d)).deriv)

/-- In the literal signed unit-width cusp frame, the original nonnegative
Laplacian has radial divergence coefficient `a²` and angular coefficient
`a⁻²`, where `a = 1/y`. -/
theorem actual_pinching_cusp_expression (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (A : SL(2,ℝ)) (y t : ℝ) (hy : 0 < y) :
    let z : ℍ := ⟨⟨t,y⟩,hy⟩
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    let G := ActualPDE.zeroExtendedLift Γ u ∘ moebiusComplex g
    let f (a x : ℝ) := G ⟨x,a⁻¹⟩
    let a := y⁻¹
    ActualPDE.positiveHyperbolicExpression Γ u (A • z) =
      -(a ^ 2 • deriv (deriv (fun x => f x t)) a +
        (2 * a) • deriv (fun x => f x t) a +
        (a ^ 2)⁻¹ • deriv (deriv (f a)) t) := by
  dsimp only
  let z : ℍ := ⟨⟨t,y⟩,hy⟩
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let F := ActualPDE.zeroExtendedLift Γ u
  let G := F ∘ moebiusComplex g
  let B (a x : ℝ) : ℂ := ⟨x,a⁻¹⟩
  let f (a x : ℝ) := G (B a x)
  let a := y⁻¹
  have hg : 0 < g.val.det := by simp [g]
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F UpperHalfPlane.upperHalfPlaneSet := hu.1
  have hM : ContDiffOn ℝ (⊤ : ℕ∞) (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have hA : AnalyticAt ℂ (moebiusComplex g) w := UpperHalfPlane.analyticAt_smul hg ⟨w,hw⟩
    exact (hA.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G UpperHalfPlane.upperHalfPlaneSet :=
    hF.comp hM (fun w _ => (g • UpperHalfPlane.ofComplex w).im_pos)
  have hZ : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
  have hGZ : ContDiffAt ℝ 2 G (z : ℂ) :=
    (hG.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hZ)).of_le (by simp)
  have hFZ : ContDiffAt ℝ 2 F ((g • z : ℍ) : ℂ) := (hF.contDiffAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)).of_le (by simp)
  have hB : ContDiffAt ℝ 2 (fun x => B x t) a := by
    have hI : ContDiffAt ℝ 2 (fun x : ℝ => x⁻¹) a := contDiffAt_id.inv (inv_ne_zero hy.ne')
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp a (contDiffAt_const.prodMk hI)
  have hBz : B a t = (z : ℂ) := by simp [B,a,z]
  have hComp : ContDiffAt ℝ 2 (G ∘ fun x => B x t) a :=
    (hBz.symm ▸ hGZ : ContDiffAt ℝ 2 G (B a t)).comp a hB
  have hR : ContDiffAt ℝ 2 (fun x => f x t) a := hComp
  have hRad := pinching_cusp_radial_expression y hy.ne' (fun x => f x t) hR
  have hVert : (fun x : ℝ => f x⁻¹ t) = (fun x : ℝ => G ((t : ℂ) + x • Complex.I)) := by
    funext x
    apply congrArg G
    apply Complex.ext <;> simp [B,Complex.real_smul]
  have hAng : f a = (fun x : ℝ => G (y • Complex.I + x • (1 : ℂ))) := by
    funext x
    apply congrArg G
    apply Complex.ext <;> simp [B,a,Complex.real_smul]
  have hzV : (t : ℂ) + y • Complex.I = (z : ℂ) := by
    apply Complex.ext <;> simp [z,Complex.real_smul]
  have hzA : y • Complex.I + t • (1 : ℂ) = (z : ℂ) := by
    rw [add_comm]
    simpa [Complex.real_smul] using hzV
  have hVertDeriv := second_deriv_along_real_line G (t : ℂ) Complex.I y (hzV.symm ▸ hGZ)
  have hAngDeriv := second_deriv_along_real_line G (y • Complex.I) 1 t (hzA.symm ▸ hGZ)
  rw [hzV] at hVertDeriv
  rw [hzA] at hAngDeriv
  rw [hVert,hVertDeriv] at hRad
  have hLap : Laplacian.laplacian G (z : ℂ) =
      fderiv ℝ (fderiv ℝ G) (z : ℂ) 1 1 + fderiv ℝ (fderiv ℝ G) (z : ℂ) Complex.I Complex.I := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(((A • z).im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian F ((A • z : ℍ) : ℂ) =
    -(a ^ 2 • deriv (deriv (fun x => f x t)) a +
      (2 * a) • deriv (fun x => f x t) a + (a ^ 2)⁻¹ • deriv (deriv (f a)) t)
  have hCov := hyperbolic_laplacian_moebius g hg F z hFZ
  change y ^ 2 • Laplacian.laplacian G (z : ℂ) =
    (A • z).im ^ 2 • Laplacian.laplacian F ((A • z : ℍ) : ℂ) at hCov
  rw [neg_mul, ← Complex.real_smul, ← hCov, hLap, smul_add, hRad, hAng, hAngDeriv]
  simp only [a, inv_pow, inv_inv]
  abel

end WP.V5.Spectral.SchulzeExact
