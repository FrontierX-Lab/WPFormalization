import Papers.WP.Proof.Spectral.Joint.MeasurableCore

/-! Borel norms of finite sections over the family and a real spectral parameter.
All scalar products are computed using the given matrix entries. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

namespace MeasurableCore
open PartialSpectral ActualOperator

variable {F : LiftedFamily group} (R : MeasurableCore F)

private def sectionAt (i : ℕ) (b : Bool) (p : Ω × ℝ) : ActualOperator.H (F.lift p.1).group :=
  if b then (R.sample p.1 i).1 else (R.sample p.1 i).2

private def tested (u : ∀ p : Ω × ℝ, ActualOperator.H (F.lift p.1).group) : Prop :=
  ∀ v : ∀ p : Ω × ℝ, ActualOperator.H (F.lift p.1).group,
    (∀ i b, Measurable (fun p => inner ℂ (R.sectionAt i b p) (v p))) →
    Measurable (fun p => inner ℂ (u p) (v p))

private theorem tested_norm (u : ∀ p : Ω × ℝ, ActualOperator.H (F.lift p.1).group)
    (hu : R.tested u) :
    Measurable (fun p => ‖u p‖) := by
  have hd : Measurable (fun p => inner ℂ (u p) (u p)) := by
    refine hu u ?_
    intro i b
    have hm := hu (R.sectionAt i b) (fun j a => (R.gram j i a b).comp measurable_fst)
    convert Complex.continuous_conj.measurable.comp hm using 1
    funext p
    exact (inner_conj_symm _ _).symm
  convert Real.continuous_sqrt.measurable.comp
    (Complex.continuous_re.measurable.comp hd) using 1
  funext p
  change ‖u p‖ = Real.sqrt (inner ℂ (u p) (u p)).re
  rw [inner_self_eq_norm_sq_to_K]
  change ‖u p‖ = Real.sqrt (((‖u p‖ : ℝ) : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

private theorem tested_residual (m : ℕ) :
    R.tested (fun p => (R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1) := by
  intro v hv
  simp only [inner_sub_left, inner_smul_left]
  have hc : Measurable (fun p : Ω × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_snd
  exact (hv m false).sub ((Complex.continuous_conj.measurable.comp hc).mul (hv m true))

theorem measurable_input_norm (m : ℕ) :
    Measurable (fun X => ‖(R.sample X m).1‖) := by
  have h : R.tested (R.sectionAt m true) := fun _ hv => hv m true
  simpa only [Function.comp_def, sectionAt, ite_true] using (R.tested_norm _ h).comp
    (show Measurable (fun X : Ω => (X, (0 : ℝ))) from measurable_id.prodMk measurable_const)

theorem measurable_residual_norm (m : ℕ) :
    Measurable (fun p : Ω × ℝ =>
      ‖(R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1‖) :=
  R.tested_norm _ (R.tested_residual m)

theorem measurable_difference_norm {n : ℕ} (j : Fin n → ℕ) (c : Fin n → ℂ) (m : ℕ) :
    Measurable (fun p : Ω × ℝ =>
      ‖(∑ i, c i • (R.sample p.1 (j i)).1) -
        ((R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1)‖) := by
  apply R.tested_norm
  intro v hv
  simp only [inner_sub_left, sum_inner, inner_smul_left]
  have h := R.tested_residual m v hv
  simp only [inner_sub_left, inner_smul_left] at h
  refine Measurable.sub (Finset.measurable_sum _ fun i _ => ?_) h
  exact measurable_const.mul (hv (j i) true)

end MeasurableCore
end WP.V5.Task2.CriticalMoving.Joint
