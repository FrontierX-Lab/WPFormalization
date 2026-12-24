import Papers.WP.Proof.Spectral.NormalWeakH1.PlaneMollification
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real mollification of both original weak derivatives and compact local approximation. -/

noncomputable section

section

set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Convolution ENNReal Topology

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem ofReal_realPlaneMollify (k f : Plane → ℝ) :
    (fun x ↦ (realPlaneMollify k f x : ℂ)) = kernelSmooth k (fun x ↦ (f x : ℂ)) := by
  funext x
  simp only [realPlaneMollify, kernelSmooth, scalarKernel, convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, Complex.real_smul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

theorem realPlaneMollify_exact_weak_coordinates
    {f dx dy k : Plane → ℝ}
    (h : WeakGradientOn univ (fun p ↦ (f p : ℂ)) (fun p ↦ (dx p : ℂ)) (fun p ↦ (dy p : ℂ)))
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (hf : MemLp f 2 volume) :
    (∀ p, fderiv ℝ (realPlaneMollify k f) p (1, 0) = realPlaneMollify k dx p) ∧
    (∀ p, fderiv ℝ (realPlaneMollify k f) p (0, 1) = realPlaneMollify k dy p) := by
  have hF := (realPlaneMollify_contDiff hk hkc hf).differentiable (by simp)
  have hCast (p v : Plane) :
      fderiv ℝ (fun x ↦ (realPlaneMollify k f x : ℂ)) p v =
        (fderiv ℝ (realPlaneMollify k f) p v : ℂ) := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp p (hF p).hasFDerivAt).fderiv
    exact congrArg (fun d : Plane →L[ℝ] ℂ ↦ d v) hd
  obtain ⟨hX, hY⟩ := kernelSmooth_weakGradient (fun p ↦ (f p : ℂ)) (fun p ↦ (dx p : ℂ))
    (fun p ↦ (dy p : ℂ)) h k hk hkc
  rw [← ofReal_realPlaneMollify k f, ← ofReal_realPlaneMollify k dx] at hX
  rw [← ofReal_realPlaneMollify k f, ← ofReal_realPlaneMollify k dy] at hY
  exact ⟨fun p ↦ Complex.ofReal_injective ((hCast p (1, 0)).symm.trans (hX p)),
    fun p ↦ Complex.ofReal_injective ((hCast p (0, 1)).symm.trans (hY p))⟩

/-- A compact smooth multiplier inside a chart yields actual compact smooth
approximants of the original function and both original product-rule derivatives. -/
theorem exists_real_compact_smooth_weak_patch_of_cutoff
    {U : Set Plane} (hU : IsOpen U)
    {f dx dy q : Plane → ℝ}
    (h : WeakGradientOn U (fun p ↦ (f p : ℂ)) (fun p ↦ (dx p : ℂ)) (fun p ↦ (dy p : ℂ)))
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqc : HasCompactSupport q)
    (hqs : tsupport q ⊆ U)
    (hf : MemLp f 2 (volume.restrict (tsupport q)))
    (hx : MemLp dx 2 (volume.restrict (tsupport q)))
    (hy : MemLp dy 2 (volume.restrict (tsupport q)))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Metric.cthickening r (tsupport q) ∧
      (∫ p, (F p - f p * q p)^2) < ε ∧
      (∫ p, (fderiv ℝ F p (1, 0) - (dx p * q p + f p * testX q p))^2) < ε ∧
      (∫ p, (fderiv ℝ F p (0, 1) - (dy p * q p + f p * testY q p))^2) < ε := by
  let u : Plane → ℝ := fun p ↦ f p * q p
  let gx : Plane → ℝ := fun p ↦ dx p * q p + f p * testX q p
  let gy : Plane → ℝ := fun p ↦ dy p * q p + f p * testY q p
  have hWeak : WeakGradientOn univ (fun p ↦ (u p : ℂ))
      (fun p ↦ (gx p : ℂ)) (fun p ↦ (gy p : ℂ)) := by
    have hExt := weakGradientOn_smooth_compact_mul hU h q hq hqc hqs
    simpa only [u, gx, gy, Complex.ofReal_mul, Complex.ofReal_add] using hExt
  have hLp (g : Plane → ℝ) (hg : MemLp g 2 (volume.restrict (tsupport q))) :
      MemLp (fun p ↦ g p * q p) 2 volume :=
    memLp_mul_of_locally_square_integrable_on_support hqc hg hq.continuous Subset.rfl
  have hLpD (v : Plane) : MemLp (fun p ↦ f p * fderiv ℝ q p v) 2 volume :=
    memLp_mul_of_locally_square_integrable_on_support hqc hf
      ((hq.continuous_fderiv (by simp)).clm_apply continuous_const)
      (tsupport_fderiv_apply_subset ℝ v)
  have hfu : MemLp u 2 volume := hLp f hf
  have hfx : MemLp gx 2 volume := (hLp dx hx).add (hLpD (1, 0))
  have hfy : MemLp gy 2 volume := (hLp dy hy).add (hLpD (0, 1))
  let family : Option Bool → Plane → ℝ
    | none => u
    | some false => gx
    | some true => gy
  have hFam : ∀ a, MemLp (family a) 2 volume := by
    rintro (_ | (_ | _))
    · exact hfu
    · exact hfx
    · exact hfy
  obtain ⟨k, hk, hkc, hks, hAppro⟩ := exists_realPlaneMollify_sq_approximation family hFam hε hr
  let F := realPlaneMollify k u
  have hus : tsupport u ⊆ tsupport q := tsupport_mul_subset_right
  have huc : HasCompactSupport u := hqc.of_isClosed_subset (isClosed_tsupport u) hus
  obtain ⟨hFc, hFs⟩ := tsupport_realPlaneMollify_subset_cthickening hkc huc hks
  have ⟨hX, hY⟩ := realPlaneMollify_exact_weak_coordinates hWeak hk hkc hfu
  refine ⟨F, realPlaneMollify_contDiff hk hkc hfu, hFc,
    hFs.trans (Metric.cthickening_subset_of_subset r hus),
    (hAppro none).2, ?_, ?_⟩
  · simpa only [F, hX, family, gx] using (hAppro (some false)).2
  · simpa only [F, hY, family, gy] using (hAppro (some true)).2

end WP.V5.Spectral.NormalWeakH1

end
