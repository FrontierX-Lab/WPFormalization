import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeGaugeAnalytic

/-! Maurer–Cartan for the right logarithmic derivative on actual complex frames. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

theorem dir_mul (A B : V → Coeff4)
    (h : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) z)
    (k : ∀ i j, DifferentiableAt ℝ (fun t => B t i j) z) (u : V) :
    dir (fun t => A t * B t) z u = dir A z u * B z + A z * dir B z u := by
  ext i j
  simp only [dir,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [fderiv_fun_sum (A := fun l t => A t i l * B t l j) (u := Finset.univ)
    (fun l _ => (h i l).mul (k l j)),_root_.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_mul (h i l) (k l j),_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

variable (g : Gauge z)

theorem dir_inverse (u : V) :
    dir (fun t => (g.frame t).inv) z u = -((g.frame z).inv * G g.frame z u * (g.frame z).inv) := by
  let A := fun t => (g.frame t).val
  let B := fun t => (g.frame t).inv
  have ha (i j) : DifferentiableAt ℝ (fun t => A t i j) z :=
    (g.regular i j).differentiableAt.restrictScalars ℝ
  have hb (i j) : DifferentiableAt ℝ (fun t => B t i j) z :=
    (g.regular_inv i j).differentiableAt.restrictScalars ℝ
  have he := dir_mul A B ha hb u
  have hc : (fun t => A t * B t) = fun _ => 1 := funext fun _ => Units.val_inv _
  have hz : dir (fun _ => (1 : Coeff4)) z u = 0 := by
    ext i j
    simp [dir]
  rw [hc,hz] at he
  have h : B z * A z = 1 := Units.inv_val _
  have hx := congrArg (B z * ·) he
  rw [mul_zero,mul_add,← mul_assoc (B z) (A z),h,one_mul,← mul_assoc] at hx
  exact eq_neg_of_add_eq_zero_right hx.symm

theorem logarithmic_derivative (u v : V) :
    dir (fun t => logarithmic g.frame t v) z u =
      dir (fun t => G g.frame t v) z u * (g.frame z).inv -
        logarithmic g.frame z v * logarithmic g.frame z u := by
  have h := dir_mul (fun t => G g.frame t v) (fun t => (g.frame t).inv)
    (fun i j => (G_smooth g v i j).differentiableAt (by simp))
    (fun i j => (g.regular_inv i j).differentiableAt.restrictScalars ℝ) u
  rw [dir_inverse,mul_neg,← sub_eq_add_neg] at h
  simpa only [logarithmic,mul_assoc] using h

/-- Antisymmetrization cancels the Hessian terms, leaving the ordered commutator. -/
theorem maurer_matrix (u v : V) :
    dir (fun t => logarithmic g.frame t v) z u - dir (fun t => logarithmic g.frame t u) z v =
      logarithmic g.frame z u * logarithmic g.frame z v -
      logarithmic g.frame z v * logarithmic g.frame z u := by
  rw [logarithmic_derivative,logarithmic_derivative,G_symmetric g u v]
  abel

theorem maurer_derivative (u v : V) (i j : Fin 4) :
    fderiv ℝ (fun t => logarithmic g.frame t v i j) z u -
      fderiv ℝ (fun t => logarithmic g.frame t u i j) z v =
      (logarithmic g.frame z u * logarithmic g.frame z v -
        logarithmic g.frame z v * logarithmic g.frame z u) i j :=
  congrArg (fun M => M i j) (maurer_matrix g u v)

theorem maurer_derivative_of_analytic (frame : V → Group4)
    (h : ∀ i j, AnalyticAt ℂ (fun t => (frame t).val i j) z) (u v : V) (i j : Fin 4) :
    fderiv ℝ (fun t => logarithmic frame t v i j) z u -
      fderiv ℝ (fun t => logarithmic frame t u i j) z v =
      (logarithmic frame z u * logarithmic frame z v -
        logarithmic frame z v * logarithmic frame z u) i j :=
  maurer_derivative (z := z) ⟨frame,h⟩ u v i j

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
