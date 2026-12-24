import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate derivatives of a holomorphic frame, including its inverse transition. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

abbrev Coeff4 := Matrix (Fin 4) (Fin 4) ℂ

/-- Differentiate each entry along a real tangent vector. -/
def dir (A : V → Coeff4) (y u : V) : Coeff4 :=
  Matrix.of fun i j => fderiv ℝ (fun t => A t i j) y u

def G (frame : V → Group4) : V → V → Coeff4 := dir fun t => (frame t).val

def logarithmic (frame : V → Group4) (y u : V) : Coeff4 :=
  G frame y u * (frame y).inv

private theorem analytic_det (A : V → Coeff4) (h : ∀ i j, AnalyticAt ℂ (fun t => A t i j) z) :
    AnalyticAt ℂ (fun t => (A t).det) z := by
  simp only [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have p : AnalyticAt ℂ (fun t => ∏ i, A t (σ i) i) z :=
    Finset.analyticAt_fun_prod _ fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs,one_smul] using p
  simp only [hs,Units.neg_smul,one_smul]
  exact p.neg

variable (g : Gauge z)

theorem Gauge.regular_inv (i j : Fin 4) :
    AnalyticAt ℂ (fun t => (g.frame t).inv i j) z := by
  let A := fun t => (g.frame t).val
  have hd : (A z).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero (g.frame z)
  have hc : AnalyticAt ℂ (fun t => ((A t).updateRow j (Pi.single i 1)).det) z := by
    apply analytic_det
    intro r s
    by_cases h : r = j
    · simp only [Matrix.updateRow_apply,h,↓reduceIte]
      exact analyticAt_const
    simp only [Matrix.updateRow_apply,ite_eq_right h]
    exact g.regular r s
  simp only [Units.inv_eq_val_inv,Matrix.GeneralLinearGroup.coe_inv,Matrix.inv_def,
    Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  exact ((analytic_det A g.regular).inv hd).mul hc

theorem G_apply (u : V) (i j : Fin 4) :
    G g.frame z u i j = fderiv ℂ (fun t => (g.frame t).val i j) z u := by
  rw [G,dir,Matrix.of_apply,(g.regular i j).differentiableAt.fderiv_restrictScalars ℝ]
  rfl

theorem G_smooth (v : V) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun t => G g.frame t v i j) z := by
  have h : ContDiffAt ℝ ∞ (fun t => (g.frame t).val i j) z :=
    (g.regular i j).contDiffAt.restrict_scalars ℝ
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem logarithmic_smooth (v : V) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun t => logarithmic g.frame t v i j) z := by
  simp only [logarithmic,Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (G_smooth g v i k).mul
    ((g.regular_inv k j).contDiffAt.restrict_scalars ℝ)

theorem logarithmic_differentiableAt (v : V) (i j : Fin 4) :
    DifferentiableAt ℝ (fun t => logarithmic g.frame t v i j) z :=
  (logarithmic_smooth g v i j).differentiableAt (by simp)

theorem G_symmetric (u v : V) :
    dir (fun t => G g.frame t v) z u = dir (fun t => G g.frame t u) z v := by
  ext i j
  let f := fun t => (g.frame t).val i j
  have h : ContDiffAt ℝ ∞ f z := (g.regular i j).contDiffAt.restrict_scalars ℝ
  have hf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun t => fderiv ℝ f t v) z u = fderiv ℝ (fun t => fderiv ℝ f t u) z v
  rw [fderiv_clm_apply hf (differentiableAt_const v),
    fderiv_clm_apply hf (differentiableAt_const u)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq u v

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
