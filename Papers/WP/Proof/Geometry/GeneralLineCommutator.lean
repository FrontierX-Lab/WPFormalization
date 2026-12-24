import Papers.WP.Proof.Geometry.LineConnectionLocal

/-! The true coordinate curvature commutator of an arbitrary smooth complex
line connection one-form. No (1,0) restriction on its real-linear one-form. -/
noncomputable section
open scoped ContDiff
open ContinuousAlternatingMap
namespace WP.Geometry.LineConnection

def scalarForm (A : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1) (A z)

def scalarOperator (A : ℂ → ℂ →L[ℝ] ℂ) (s : ℂ → ℂ) (z v : ℂ) : ℂ :=
  fderiv ℝ s z v + A z v * s z

theorem scalarForm_smooth (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (scalarForm A) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).contDiff.comp hA

theorem extDeriv_scalarForm (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiff ℝ ∞ A)
    (z : ℂ) (v : Fin 2 → ℂ) :
    extDeriv (scalarForm A) z v =
      fderiv ℝ A z (v 0) (v 1) - fderiv ℝ A z (v 1) (v 0) := by
  rw [extDeriv_apply ((scalarForm_smooth A hA).differentiable (by simp)).differentiableAt]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
    fderiv ℝ (fun x => scalarForm A x (i.removeNth v)) z (v i)) = _
  rw [Fin.sum_univ_two]
  have hd (w : Fin 1 → ℂ) :
      HasFDerivAt (fun x => scalarForm A x w)
        ((ContinuousLinearMap.apply ℝ ℂ (w 0)).comp (fderiv ℝ A z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (w 0)).hasFDerivAt.comp z
      ((hA.differentiable (by simp) z).hasFDerivAt)
  simp only [(hd _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  simp [Fin.removeNth, sub_eq_add_neg]

theorem scalarOperator_twice (A : ℂ → ℂ →L[ℝ] ℂ) (s : ℂ → ℂ)
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    scalarOperator A (fun q => scalarOperator A s q w) z v =
      fderiv ℝ (fderiv ℝ s) z v w +
        (A z w * fderiv ℝ s z v + s z * fderiv ℝ A z v w) +
        A z v * (fderiv ℝ s z w + A z w * s z) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) z :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hs' := hs.differentiable (by norm_num) z
  have hAw := (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z
    ((hA.differentiable (by simp) z).hasFDerivAt)
  have hh := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z hds.hasFDerivAt).add
    (hAw.mul hs'.hasFDerivAt)
  have hh' : HasFDerivAt (fun q => scalarOperator A s q w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ s) z) +
        (A z w) • fderiv ℝ s z +
        s z • ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ A z))) z := by
    convert hh using 1
    · funext q; rfl
    · simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      module
  change fderiv ℝ (fun q => scalarOperator A s q w) z v + _ = _
  rw [hh'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, scalarOperator]
  ring

theorem scalarOperator_commutator (A : ℂ → ℂ →L[ℝ] ℂ) (s : ℂ → ℂ)
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    scalarOperator A (fun q => scalarOperator A s q w) z v -
      scalarOperator A (fun q => scalarOperator A s q v) z w =
      extDeriv (scalarForm A) z ![v,w] * s z := by
  rw [scalarOperator_twice A s hA hs z v w, scalarOperator_twice A s hA hs z w v,
    (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w, extDeriv_scalarForm A hA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end WP.Geometry.LineConnection
