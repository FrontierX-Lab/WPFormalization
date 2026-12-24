import Papers.WP.Proof.Geometry.ConformalLocalMetric

/-! Actual curvature of a complex line connection with an arbitrary smooth
`(1,0)` coefficient, as the commutator on C² sections. -/

noncomputable section
open scoped ContDiff
open ContinuousLinearMap ContinuousAlternatingMap

namespace WP.Geometry.ConformalChern

def scalarLineForm (A : ℂ → ℂ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (A z • ContinuousLinearMap.id ℝ ℂ)

def scalarLineDerivative (A s : ℂ → ℂ) (z v : ℂ) : ℂ :=
  fderiv ℝ s z v + A z * v * s z

theorem scalarLineForm_contDiff (A : ℂ → ℂ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (scalarLineForm A) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).contDiff.comp
    (hA.smul contDiff_const)

theorem extDeriv_scalarLineForm (A : ℂ → ℂ) (hA : ContDiff ℝ ∞ A)
    (z : ℂ) (v : Fin 2 → ℂ) :
    extDeriv (scalarLineForm A) z v =
      fderiv ℝ A z (v 0) * v 1 - fderiv ℝ A z (v 1) * v 0 := by
  rw [extDeriv_apply ((scalarLineForm_contDiff A hA).differentiable (by simp)).differentiableAt]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
    fderiv ℝ (fun x => scalarLineForm A x (i.removeNth v)) z (v i)) = _
  rw [Fin.sum_univ_two]
  have hd (w : Fin 1 → ℂ) :
      HasFDerivAt (fun x => scalarLineForm A x w) (w 0 • fderiv ℝ A z) z :=
    ((hA.differentiable (by simp) z).hasFDerivAt).mul_const (w 0)
  simp only [(hd _).fderiv, _root_.smul_apply, smul_eq_mul]
  simp [Fin.removeNth]
  ring

theorem scalarLineDerivative_twice (A s : ℂ → ℂ) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    scalarLineDerivative A (fun q => scalarLineDerivative A s q w) z v =
      fderiv ℝ (fderiv ℝ s) z v w +
      (A z * w * fderiv ℝ s z v + s z * w * fderiv ℝ A z v) +
      A z * v * (fderiv ℝ s z w + A z * w * s z) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) z :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hs' := hs.differentiable (by norm_num) z
  have hc := hA.differentiable (by simp) z
  have hh := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z hds.hasFDerivAt).add
    ((hc.hasFDerivAt.mul_const w).mul hs'.hasFDerivAt)
  have hh' : HasFDerivAt (fun q => scalarLineDerivative A s q w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ s) z) +
        (A z * w) • fderiv ℝ s z + s z • (w • fderiv ℝ A z)) z := by
    convert hh using 1
    · funext q; rfl
    · module
  change fderiv ℝ (fun q => scalarLineDerivative A s q w) z v + _ = _
  rw [hh'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, scalarLineDerivative]
  ring

theorem scalarLineDerivative_commutator (A s : ℂ → ℂ) (hA : ContDiff ℝ ∞ A)
    (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    scalarLineDerivative A (fun q => scalarLineDerivative A s q w) z v -
      scalarLineDerivative A (fun q => scalarLineDerivative A s q v) z w =
        extDeriv (scalarLineForm A) z ![v,w] * s z := by
  rw [scalarLineDerivative_twice A s hA hs z v w,
    scalarLineDerivative_twice A s hA hs z w v]
  rw [(hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w,
    extDeriv_scalarLineForm A hA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end WP.Geometry.ConformalChern
