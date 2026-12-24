import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualSurfacePeriodicTrace
import Papers.WP.Proof.Spectral.Funnel.Energy.ModeProjection
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! The literal upper-half-plane Laplacian in the physical Fermi coordinates. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Filter Set
open scoped UpperHalfPlane _root_.Topology InnerProductSpace MatrixGroups

private lemma second_derivative_along {f : ℂ → ℂ} {c c' : ℝ → ℂ}
    {c'' : ℂ} {t : ℝ} (hf : ContDiffAt ℝ 2 f (c t))
    (hc : ∀ᶠ x in 𝓝 t, HasDerivAt c (c' x) x) (hc' : HasDerivAt c' c'' t) :
    deriv (deriv (f ∘ c)) t =
      fderiv ℝ (fderiv ℝ f) (c t) (c' t) (c' t) + fderiv ℝ f (c t) c'' := by
  have hct := hc.self_of_nhds
  have hdf : HasDerivAt (fderiv ℝ f ∘ c)
      (fderiv ℝ (fderiv ℝ f) (c t) (c' t)) t :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hct
  have heq : deriv (f ∘ c) =ᶠ[𝓝 t] fun x => fderiv ℝ f (c x) (c' x) := by
    filter_upwards [hc, hct.continuousAt.eventually (hf.eventually (by simp))] with x hx hfx
    exact ((hfx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hx).deriv
  exact heq.deriv_eq.trans (hdf.clm_apply hc').deriv

private lemma laplacian_diagonal (f : ℂ → ℂ) (z : ℂ) :
    Laplacian.laplacian f z =
      fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma trace_rotated (H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (w : ℂ) :
    H w w + H (w * Complex.I) (w * Complex.I) =
      Complex.normSq w • (H 1 1 + H Complex.I Complex.I) := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
  have hwi : w * Complex.I = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
    simpa only [Complex.real_smul, mul_one, Complex.mul_I_re, Complex.mul_I_im] using
      (Complex.re_add_im (w * Complex.I)).symm
  calc
    _ = H (w.re • (1 : ℂ) + w.im • Complex.I) (w.re • (1 : ℂ) + w.im • Complex.I) +
        H ((-w.im) • (1 : ℂ) + w.re • Complex.I) ((-w.im) • (1 : ℂ) + w.re • Complex.I) := by
      rw [← hw, ← hwi]
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply]
      simp only [Complex.normSq_apply, Complex.real_smul]
      push_cast
      ring

private def fermiComplex (s r t : ℝ) : ℂ := (fermiPoint r (s * t) : ℍ)

private def fermiRadialComplex (s r t : ℝ) : ℂ :=
  ⟨Real.exp (s * t) / Real.cosh r ^ 2,
    -Real.exp (s * t) * Real.sinh r / Real.cosh r ^ 2⟩

private lemma hasDerivAt_complex_mk {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun x => (⟨a x, b x⟩ : ℂ)) ⟨a', b'⟩ t := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hb)

private lemma radial_fermi (s r t : ℝ) :
    HasDerivAt (fun x => fermiComplex s x t) (fermiRadialComplex s r t) r := by
  exact hasDerivAt_complex_mk (fermiPoint_re_radial_derivative r (s * t))
    (fermiPoint_im_radial_derivative r (s * t))

private lemma angular_fermi (s r t : ℝ) :
    HasDerivAt (fermiComplex s r) (s • fermiComplex s r t) t := by
  have hl := (hasDerivAt_id t).const_mul s
  have h := hasDerivAt_complex_mk
    ((fermiPoint_re_longitudinal_derivative r (s * t)).comp t hl)
    ((fermiPoint_im_longitudinal_derivative r (s * t)).comp t hl)
  convert h using 1
  · rfl
  · apply Complex.ext <;> simp only [fermiComplex, fermiPoint, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    all_goals ring

private lemma radial2_fermi (s r t : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun x => fermiRadialComplex s x t)
      (-(Real.sinh r / Real.cosh r) • fermiRadialComplex s r t -
        ((s * Real.cosh r) ^ 2)⁻¹ • (s ^ 2 • fermiComplex s r t)) r := by
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hc2 : Real.cosh r ^ 2 ≠ 0 := pow_ne_zero _ hc
  have hC := (Real.hasDerivAt_cosh r).pow 2
  have hx := (hasDerivAt_const r (Real.exp (s * t))).div hC hc2
  have hy := ((Real.hasDerivAt_sinh r).const_mul (-Real.exp (s * t))).div hC hc2
  have h := hasDerivAt_complex_mk hx hy
  convert h using 1
  · rfl
  · apply Complex.ext <;> simp only [fermiRadialComplex, fermiComplex, fermiPoint,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, zero_sub,
      Pi.pow_apply]
    · field_simp; ring
    · field_simp
      ring_nf
      linear_combination Real.cosh r * Real.cosh_sq_sub_sinh_sq r

private lemma angular_fermi_rotated (s r t : ℝ) :
    s • fermiComplex s r t = (s * Real.cosh r) • (fermiRadialComplex s r t * Complex.I) := by
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  apply Complex.ext <;> simp only [fermiComplex, fermiPoint, fermiRadialComplex,
    Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, add_zero, mul_one, sub_zero, zero_sub] <;>
    field_simp

private lemma radial_fermi_normSq (s r t : ℝ) :
    Complex.normSq (fermiRadialComplex s r t) = (fermiPoint r (s * t)).im ^ 2 := by
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  change (Real.exp (s * t) / Real.cosh r ^ 2) * (Real.exp (s * t) / Real.cosh r ^ 2) +
    (-Real.exp (s * t) * Real.sinh r / Real.cosh r ^ 2) *
      (-Real.exp (s * t) * Real.sinh r / Real.cosh r ^ 2) =
    (Real.exp (s * t) / Real.cosh r) ^ 2
  field_simp
  ring_nf
  linear_combination -(Real.cosh_sq_sub_sinh_sq r)

private lemma fermi_complex_smooth (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fermiComplex s p.1 p.2) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cosh p.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sinh p.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.exp (s * p.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have hNZ (p : ℝ × ℝ) : Real.cosh p.1 ≠ 0 := (Real.cosh_pos _).ne'
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((hE.mul hS).div hC hNZ).prodMk (hE.div hC hNZ))

private lemma radial_curve (r t : ℝ) : HasDerivAt (fun x : ℝ => (x,t)) (1,0) r := by
  simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r t)

private lemma angular_curve (r t : ℝ) : HasDerivAt (fun x : ℝ => (r,x)) (0,1) t := by
  simpa using (hasDerivAt_const t r).prodMk (hasDerivAt_id t)

private lemma fermi_trace_hessian (H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (s r t : ℝ) (hs : s ≠ 0) :
    H (fermiRadialComplex s r t) (fermiRadialComplex s r t) +
      ((s * Real.cosh r) ^ 2)⁻¹ • H (s • fermiComplex s r t) (s • fermiComplex s r t) =
    (fermiPoint r (s * t)).im ^ 2 • (H 1 1 + H Complex.I Complex.I) := by
  have hsc : s * Real.cosh r ≠ 0 := mul_ne_zero hs (Real.cosh_pos r).ne'
  rw [angular_fermi_rotated]
  simp only [map_smul, smul_apply, ← mul_smul]
  have hmul : ((s * Real.cosh r) ^ 2)⁻¹ * ((s * Real.cosh r) * (s * Real.cosh r)) = 1 := by
    rw [← pow_two, inv_mul_cancel₀ (pow_ne_zero _ hsc)]
  rw [hmul, one_smul, trace_rotated, radial_fermi_normSq]

/-- In the actual upper-half-plane chart of physical scale s, the Euclidean
Laplacian times the Poincare y-squared factor gives the Fermi differential expression. -/
theorem physical_fermi_laplacian (s : ℝ) (hs : s ≠ 0) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f UpperHalfPlane.upperHalfPlaneSet) (r t : ℝ) :
    let z := fermiPoint r (s*t);
    let v := fun p : ℝ × ℝ => f ((fermiPoint p.1 (s * p.2) : ℍ) : ℂ);
    radialPartial (radialPartial v) (r, t) +
      (Real.sinh r / Real.cosh r) • radialPartial v (r, t) +
      ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial v) (r, t) =
    z.im ^ 2 • Laplacian.laplacian f (z : ℂ) := by
  dsimp only
  let z := fermiComplex s r t
  let v : ℝ × ℝ → ℂ := fun p => f (fermiComplex s p.1 p.2)
  have hzpos : z ∈ UpperHalfPlane.upperHalfPlaneSet := (fermiPoint r (s * t)).im_pos
  have hav : ContDiffAt ℝ 2 f z :=
    ((hf (fermiComplex s r t) hzpos).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos)).of_le (by simp)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := by
    rw [← contDiffOn_univ]
    exact hf.comp (fermi_complex_smooth s).contDiffOn
      (fun p _ => (fermiPoint p.1 (s * p.2)).im_pos)
  have hvr : ContDiff ℝ (⊤ : ℕ∞) (radialPartial v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hvt : ContDiff ℝ (⊤ : ℕ∞) (angularPartial v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hr (x : ℝ) : deriv (fun y => v (y, t)) x = radialPartial v (x,t) := by
    have h := ((hvd (x, t)).hasFDerivAt.comp_hasDerivAt x (radial_curve x t)).deriv
    exact h
  have ht (x : ℝ) : deriv (fun y => v (r, y)) x = angularPartial v (r,x) := by
    have h := ((hvd (r, x)).hasFDerivAt.comp_hasDerivAt x (angular_curve r x)).deriv
    exact h
  have hrr : radialPartial (radialPartial v) (r,t) = deriv (deriv (fun y => v (y,t))) r := by
    rw [funext hr]
    exact ((hvr.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r (radial_curve r t)).deriv.symm
  have htt : angularPartial (angularPartial v) (r,t) = deriv (deriv (fun y => v (r,y))) t := by
    rw [funext ht]
    exact ((hvt.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt t (angular_curve r t)).deriv.symm
  have hd1 := second_derivative_along (c := fun x => fermiComplex s x t) (t := r)
    hav (Eventually.of_forall fun x => radial_fermi s x t) (radial2_fermi s r t hs)
  have hangular2 : HasDerivAt (fun x => s • fermiComplex s r x)
      (s ^ 2 • fermiComplex s r t) t := by
    rw [pow_two, mul_smul]
    exact (angular_fermi s r t).const_smul s
  have hd2 := second_derivative_along (c := fermiComplex s r) (t := t)
    hav (Eventually.of_forall fun x => angular_fermi s r x)
    hangular2
  have hdr := (hav.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (radial_fermi s r t)
  change radialPartial (radialPartial v) (r,t) +
    (Real.sinh r / Real.cosh r) • radialPartial v (r,t) +
    ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial v) (r,t) = _
  rw [hrr, htt, ← hr r]
  change deriv (deriv (f ∘ fun x => fermiComplex s x t)) r +
      (Real.sinh r / Real.cosh r) • deriv (f ∘ fun x => fermiComplex s x t) r +
      ((s * Real.cosh r) ^ 2)⁻¹ • deriv (deriv (f ∘ fermiComplex s r)) t = _
  rw [hd1, hd2, hdr.deriv, laplacian_diagonal]
  let H := fderiv ℝ (fderiv ℝ f) z
  let D := fderiv ℝ f z
  let a := Real.sinh r / Real.cosh r
  let b := ((s * Real.cosh r) ^ 2)⁻¹
  let u := fermiRadialComplex s r t
  let w := s • z
  change H u u + D ((-a) • u - b • (s ^ 2 • z)) + a • D u +
    b • (H w w + D (s ^ 2 • z)) =
    (fermiPoint r (s * t)).im ^ 2 • (H 1 1 + H Complex.I Complex.I)
  rw [← fermi_trace_hessian H s r t hs]
  change _ = H u u + b • H w w
  rw [neg_smul, map_sub, map_neg]
  simp only [map_smul, smul_add]
  abel

/-- The original period-one normalized cusp has physical height
Y exp(r) at distance r from its horocycle of length 1/Y. -/
def logarithmicCuspPoint (Y : ℝ) (hY : 0<Y) (p : ℝ × ℝ) : ℍ :=
  ⟨⟨p.2,Y*Real.exp p.1⟩,mul_pos hY (Real.exp_pos _)⟩

/-- The exact Poincaré differential expression in radial and unit-period
angular cusp coordinates. -/
theorem physical_cusp_laplacian_c2 (Y : ℝ) (hY : 0<Y) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 2 f UpperHalfPlane.upperHalfPlaneSet) (r t : ℝ) :
    let z := logarithmicCuspPoint Y hY (r,t)
    let v := fun p : ℝ × ℝ => f (logarithmicCuspPoint Y hY p : ℂ)
    radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
      z.im^2 • angularPartial (angularPartial v) (r,t) =
      z.im^2 • Laplacian.laplacian f (z:ℂ) := by
  dsimp only
  let Z (p : ℝ × ℝ) : ℂ := logarithmicCuspPoint Y hY p
  let z := Z (r,t)
  let y (x : ℝ) := Y*Real.exp x
  let v : ℝ × ℝ → ℂ := fun p => f (Z p)
  have hzpos : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
    (logarithmicCuspPoint Y hY (r,t)).im_pos
  have hav : ContDiffAt ℝ 2 f z :=
    (hf z hzpos).contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos)
  have hZ : ContDiff ℝ 2 Z :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_snd.prodMk (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)))
  have hv : ContDiff ℝ 2 v := by
    rw [←contDiffOn_univ]
    exact hf.comp hZ.contDiffOn (fun p _ => (logarithmicCuspPoint Y hY p).im_pos)
  have hvr : ContDiff ℝ 1 (radialPartial v) :=
    (hv.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hvt : ContDiff ℝ 1 (angularPartial v) :=
    (hv.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hvd : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hr (x : ℝ) : deriv (fun p => v (p,t)) x = radialPartial v (x,t) := by
    have h := ((hvd (x,t)).hasFDerivAt.comp_hasDerivAt x (radial_curve x t)).deriv
    exact h
  have ht (x : ℝ) : deriv (fun p => v (r,p)) x = angularPartial v (r,x) :=
    ((hvd (r,x)).hasFDerivAt.comp_hasDerivAt x (angular_curve r x)).deriv
  have hrr : radialPartial (radialPartial v) (r,t) = deriv (deriv (fun p => v (p,t))) r := by
    rw [funext hr]
    exact ((hvr.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r (radial_curve r t)).deriv.symm
  have htt : angularPartial (angularPartial v) (r,t) = deriv (deriv (fun p => v (r,p))) t := by
    rw [funext ht]
    exact ((hvt.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt t (angular_curve r t)).deriv.symm
  have hVertical (x : ℝ) : HasDerivAt (fun p => Z (p,t)) (⟨0,y x⟩:ℂ) x :=
    hasDerivAt_complex_mk (hasDerivAt_const x t) ((Real.hasDerivAt_exp x).const_mul Y)
  have hVertical' : HasDerivAt (fun x => (⟨0,y x⟩:ℂ)) (⟨0,y r⟩:ℂ) r :=
    hasDerivAt_complex_mk (hasDerivAt_const r 0) ((Real.hasDerivAt_exp r).const_mul Y)
  have hHorizontal (x : ℝ) : HasDerivAt (fun p => Z (r,p)) (1:ℂ) x :=
    hasDerivAt_complex_mk (hasDerivAt_id x) (hasDerivAt_const x (y r))
  have hVertical₂ := second_derivative_along (c:=fun p => Z (p,t)) (t:=r)
    hav (Eventually.of_forall hVertical) hVertical'
  have hHorizontal₂ := second_derivative_along (c:=fun p => Z (r,p)) (t:=t)
    hav (Eventually.of_forall hHorizontal) (hasDerivAt_const t (1:ℂ))
  have hVertical₁ := (hav.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hVertical r)
  change radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
    y r^2 • angularPartial (angularPartial v) (r,t) = y r^2 • Laplacian.laplacian f z
  rw [hrr,htt,←hr r]
  change deriv (deriv (f ∘ fun x => Z (x,t))) r-deriv (f ∘ fun x => Z (x,t)) r +
    y r^2 • deriv (deriv (f ∘ fun x => Z (r,x))) t = _
  rw [hVertical₂,hHorizontal₂,hVertical₁.deriv,laplacian_diagonal]
  rw [show (⟨0,y r⟩:ℂ)=y r • Complex.I by apply Complex.ext <;> simp [Complex.real_smul]]
  simp only [map_zero,add_zero,map_smul,smul_apply,←mul_smul,smul_add,pow_two]
  abel

/-- The exact Poincaré differential expression in radial and unit-period
angular cusp coordinates. -/
theorem physical_cusp_laplacian (Y : ℝ) (hY : 0<Y) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f UpperHalfPlane.upperHalfPlaneSet) (r t : ℝ) :
    let z := logarithmicCuspPoint Y hY (r,t)
    let v := fun p : ℝ × ℝ => f (logarithmicCuspPoint Y hY p : ℂ)
    radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
      z.im^2 • angularPartial (angularPartial v) (r,t) =
      z.im^2 • Laplacian.laplacian f (z:ℂ) :=
  physical_cusp_laplacian_c2 Y hY f (hf.of_le (by simp)) r t

private lemma straight_complex_line (z w : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => z + x • w) w t := by
  simpa using (((hasDerivAt_id t).smul_const w).const_add z)

private lemma hessian_comp_along (f g : ℂ → ℂ) (z w : ℂ)
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z w w =
      fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z w) (fderiv ℝ g z w) +
        fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z w w) := by
  let c : ℝ → ℂ := fun x => z + x • w
  let d : ℝ → ℂ := fun x => fderiv ℝ g (c x) w
  have hc (x : ℝ) : HasDerivAt c w x := straight_complex_line z w x
  have hc0 : c 0 = z := by simp [c]
  have hgc : ContDiffAt ℝ 2 g (c 0) := hc0 ▸ hg
  have hFgc : ContDiffAt ℝ 2 f ((g ∘ c) 0) := by simpa only [Function.comp_apply, hc0] using hf
  have hF : ContDiffAt ℝ 2 (f ∘ g) (c 0) := by
    rw [hc0]
    exact hf.comp z hg
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (g ∘ c) (d t) t := by
    filter_upwards [(hc 0).continuousAt.eventually (hgc.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hHgc : DifferentiableAt ℝ (fderiv ℝ g) (c 0) :=
    (hgc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hd' : HasDerivAt d (fderiv ℝ (fderiv ℝ g) z w w) 0 := by
    simpa only [d, Function.comp_apply, hc0, ContinuousLinearMap.map_zero, add_zero] using
      (hHgc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) w)
  have he₁ := second_derivative_along hF (Eventually.of_forall hc)
    (hasDerivAt_const (0 : ℝ) w)
  have he₂ := second_derivative_along hFgc hd hd'
  simp only [hc0, map_zero, add_zero] at he₁
  rw [← he₁]
  simpa only [d, Function.comp_assoc, Function.comp_apply, hc0] using he₂

private lemma laplacian_comp_analytic (f g : ℂ → ℂ) (z d : ℂ)
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) (hd : HasDerivAt g d z) :
    Laplacian.laplacian (f ∘ g) z =
      Complex.normSq d • Laplacian.laplacian f (g z) := by
  have hg₂ : ContDiffAt ℝ 2 g z := (hg.contDiffAt (n := 2)).restrict_scalars ℝ
  let D := fderiv ℝ f (g z)
  let H := fderiv ℝ (fderiv ℝ f) (g z)
  have hF : fderiv ℝ g z = d • (1 : ℂ →L[ℝ] ℂ) := hd.complexToReal_fderiv.fderiv
  rw [laplacian_diagonal, hessian_comp_along f g z 1 hf hg₂,
    hessian_comp_along f g z Complex.I hf hg₂, hF]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  rw [laplacian_diagonal f, ← trace_rotated H d]
  have hzero : Laplacian.laplacian g z = 0 := hg.harmonicAt.2.self_of_nhds
  have hsum : D (fderiv ℝ (fderiv ℝ g) z 1 1) +
      D (fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I) = 0 := by
    rw [← map_add, ← laplacian_diagonal, hzero, map_zero]
  change H d d + D _ + (H (d * Complex.I) (d * Complex.I) + D _) = _
  calc
    _ = (H d d + H (d * Complex.I) (d * Complex.I)) +
      (D (fderiv ℝ (fderiv ℝ g) z 1 1) + D (fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I)) := by abel
    _ = _ := by rw [hsum, add_zero]

/-- Preservation of the literal y-squared Euclidean Laplacian by the actual positive Möbius action. -/
theorem hyperbolic_laplacian_moebius (G : GL (Fin 2) ℝ) (hG : 0 < G.val.det)
    (f : ℂ → ℂ) (z : ℍ) (hf : ContDiffAt ℝ 2 f ((G • z : ℍ) : ℂ)) :
    z.im ^ 2 • Laplacian.laplacian (f ∘ moebiusComplex G) (z : ℂ) =
      (G • z).im ^ 2 • Laplacian.laplacian f ((G • z : ℍ) : ℂ) := by
  let d : ℂ := G.val.det / UpperHalfPlane.denom G z ^ 2
  have hd : HasDerivAt (moebiusComplex G) d (z : ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hG z).hasDerivAt
  have hac : AnalyticAt ℂ (moebiusComplex G) (z : ℂ) :=
    UpperHalfPlane.analyticAt_smul hG z
  have hval : moebiusComplex G (z : ℂ) = ((G • z : ℍ) : ℂ) := by simp [moebiusComplex]
  have hscale : z.im ^ 2 * Complex.normSq d = (G • z).im ^ 2 := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change z.im ^ 2 * Complex.normSq d =
      (|G.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom G z)) ^ 2
    rw [abs_of_pos hG]
    simp only [d, map_div₀, map_pow, Complex.normSq_ofReal, div_pow]
    ring
  rw [laplacian_comp_analytic f (moebiusComplex G) (z : ℂ) d (hval.symm ▸ hf) hac hd,
    hval, ← mul_smul, hscale]

open WP.Geometry.HyperbolicModel Axial Axial.Classification

section Actual

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The positive differential expression of any genuine smooth quotient
function, evaluated on the physical Fermi chart. -/
theorem actual_fermi_laplacian_expression (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (A : SL(2, ℝ)) (s : ℝ) (hs : 0 < s) :
    let v := complexConjugatedFermiPullback Γ u A s
    ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ r t : ℝ,
      ActualPDE.positiveHyperbolicExpression Γ u (A • fermiPoint r (s * t)) =
        -(radialPartial (radialPartial v) (r, t) + (Real.sinh r / Real.cosh r) • radialPartial v (r, t) +
          ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial v) (r, t)) := by
  dsimp only
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let F := ActualPDE.zeroExtendedLift Γ u
  let G := F ∘ moebiusComplex g
  have hg : 0 < g.val.det := by simp [g]
  have hmob : ContDiffOn ℝ (⊤ : ℕ∞) (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have ha : ContDiffAt ℂ (⊤ : ℕ∞) (moebiusComplex g) z :=
      (UpperHalfPlane.analyticAt_smul hg (⟨z, hz⟩ : ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F UpperHalfPlane.upperHalfPlaneSet := hu.1
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G UpperHalfPlane.upperHalfPlaneSet :=
    hF.comp hmob (fun z _ => (g • UpperHalfPlane.ofComplex z).im_pos)
  have hv : (fun p : ℝ × ℝ => G (fermiComplex s p.1 p.2)) =
      complexConjugatedFermiPullback Γ u A s := by
    funext p
    change F (moebiusComplex g ((fermiPoint p.1 (s * p.2) : ℍ) : ℂ)) = _
    simp only [moebiusComplex, UpperHalfPlane.ofComplex_apply]
    exact actual_complex_lift_projection Γ u (A • fermiPoint p.1 (s * p.2))
  constructor
  · rw [← hv, ← contDiffOn_univ]
    exact hG.comp (fermi_complex_smooth s).contDiffOn (fun p _ => (fermiPoint p.1 (s * p.2)).im_pos)
  · intro r t
    let z := fermiPoint r (s * t)
    have hP := physical_fermi_laplacian s hs.ne' G hG r t
    dsimp only at hP
    change radialPartial (radialPartial (fun p : ℝ × ℝ => G (fermiComplex s p.1 p.2))) (r, t) +
      (Real.sinh r / Real.cosh r) • radialPartial (fun p : ℝ × ℝ => G (fermiComplex s p.1 p.2)) (r, t) +
      ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial
        (angularPartial (fun p : ℝ × ℝ => G (fermiComplex s p.1 p.2))) (r, t) =
      z.im ^ 2 • Laplacian.laplacian G (z : ℂ) at hP
    rw [hv] at hP
    rw [hP]
    have hz : ((g • z : ℍ) : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := (g • z).im_pos
    have hFs : ContDiffAt ℝ 2 F ((g • z : ℍ) : ℂ) :=
      ((hF _ hz).contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le (by simp)
    rw [hyperbolic_laplacian_moebius g hg F z hFs]
    change -(((A • z).im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian F ((A • z : ℍ) : ℂ) =
      -((g • z).im ^ 2 • Laplacian.laplacian F ((g • z : ℍ) : ℂ))
    change _ = -((A • z).im ^ 2 • Laplacian.laplacian F ((A • z : ℍ) : ℂ))
    simp only [Complex.real_smul, neg_mul]

private lemma smooth_fermi_lift_equation (u : ActualPDE.Surface Γ → ℂ) (β : ℝ)
    (hu : ActualPDE.IsEigenSection Γ β u) (A : SL(2, ℝ)) (s : ℝ) (hs : 0 < s) :
    let v := complexConjugatedFermiPullback Γ u A s
    ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ r t : ℝ,
      radialPartial (radialPartial v) (r, t) + (Real.sinh r / Real.cosh r) • radialPartial v (r, t) +
        ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial v) (r, t) =
      (-β) • v (r, t) := by
  obtain ⟨hsm, hExpr⟩ := actual_fermi_laplacian_expression Γ u hu.1 A s hs
  refine ⟨hsm, fun r t => ?_⟩
  have he := (hExpr r t).symm.trans (hu.2 (A • fermiPoint r (s * t)))
  change -_ = (β : ℂ) * complexConjugatedFermiPullback Γ u A s (r, t) at he
  simpa only [Complex.real_smul, Complex.ofReal_neg, neg_mul, neg_neg] using congrArg Neg.neg he

/-- Smoothness of the actual quotient pullback in the physical Fermi chart. -/
theorem actual_fermi_pullback_contDiff (u : ActualPDE.Surface Γ → ℂ) (β : ℝ)
    (hu : ActualPDE.IsEigenSection Γ β u) (A : SL(2, ℝ)) (s : ℝ) (hs : 0 < s) :
    ContDiff ℝ (⊤ : ℕ∞) (complexConjugatedFermiPullback Γ u A s) :=
  (smooth_fermi_lift_equation Γ u β hu A s hs).1

/-- The Fourier coefficient is taken from the given quotient eigensection, using
the physical Fermi coordinates and period of the actual deck transformation. -/
theorem actual_eigenfunction_mode_projection (u : ActualPDE.Surface Γ → ℂ) (β : ℝ)
    (hu : ActualPDE.IsEigenSection Γ β u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (m : ℤ) (r : ℝ) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let a := actualRadialCoefficient v m;
    -deriv (deriv a) r - (Real.sinh r / Real.cosh r) • deriv a r +
      (4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (s * Real.cosh r) ^ 2 - β) • a r = 0 := by
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  have hv := smooth_fermi_lift_equation Γ u β hu (conjugator gamma hgamma) s
    (translationLength_pos _ hgamma)
  have hp := actual_quotient_Fermi_periodic Γ u gamma hgamma
  exact mode_projection s β v hv.1 m r (hp r) (hv.2 r)

/-- K.13 on the actual Fourier coefficient of the given eigenfunction,
conjugated by the square root of the physical funnel density. -/
theorem actual_eigenfunction_mode_K13 (u : ActualPDE.Surface Γ → ℂ) (k : ℝ)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (m : ℤ) (r : ℝ) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let a := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x;
    -deriv (deriv a) r +
      (k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2) • a r = 0 := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  have hs : 0 < s := translationLength_pos _ hgamma
  have hv := (smooth_fermi_lift_equation Γ u _ hu (conjugator gamma hgamma) s hs).1
  have ha := contDiff_actualRadialCoefficient v (hv.of_le (by simp)) m
  have hD : deriv (actualRadialCoefficient v m) = actualRadialCoefficient (radialPartial v) m := by
    funext x
    exact (hasDerivAt_actualRadialCoefficient v (hv.of_le (by simp)) m x).deriv
  have hV : ContDiff ℝ 1 (radialPartial v) := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : Differentiable ℝ (deriv (actualRadialCoefficient v m)) :=
    hD ▸ (contDiff_actualRadialCoefficient _ hV m).differentiable (by simp)
  have hconj := radial_funnel_conjugation s k hs m (actualRadialCoefficient v m)
    (ha.differentiable (by simp)) hd r
  dsimp only at hconj
  rw [hconj, actual_eigenfunction_mode_projection Γ u _ hu gamma hgamma m r, smul_zero]

end Actual

end WP.V5.Spectral.FunnelModes
