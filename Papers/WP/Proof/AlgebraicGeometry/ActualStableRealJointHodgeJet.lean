import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeHolomorphic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! First differentials of holomorphic changes of the four dual frames. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

abbrev Forms (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  ExteriorAlgebra ℂ (V →L[ℂ] ℂ)
abbrev Mat (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Matrix (Fin 4) (Fin 4) (Forms V)
abbrev Group4 := Matrix.GeneralLinearGroup (Fin 4) ℂ

/-- A change of coordinates along a complex parameter at the given point. -/
structure Gauge (z : V) where
  frame : V → Group4
  regular : ∀ i j : Fin 4, AnalyticAt ℂ (fun t => (frame t).val i j) z

namespace Gauge

variable (g h : Gauge z)

instance : Mul (Gauge z) where
  mul g h := {
    frame := fun t => g.frame t * h.frame t
    regular := by
      intro i j
      simp only [Units.val_mul, Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ =>
        (g.regular i k).mul (h.regular k j) }

def coeff : Mat V := (algebraMap ℂ (Forms V)).mapMatrix (g.frame z).val

def back : Mat V := (algebraMap ℂ (Forms V)).mapMatrix (g.frame z).inv

def diff : Mat V := Matrix.of fun i j =>
  ExteriorAlgebra.ι ℂ (fderiv ℂ (fun t => (g.frame t).val i j) z)

theorem cancel : g.coeff * g.back = 1 := by
  rw [coeff, back, ← map_mul, Units.val_inv, map_one]

theorem cancel' : g.back * g.coeff = 1 := by
  rw [coeff, back, ← map_mul, Units.inv_val, map_one]

theorem coeff_mul : (g * h).coeff = g.coeff * h.coeff :=
  map_mul (algebraMap ℂ (Forms V)).mapMatrix (g.frame z).val (h.frame z).val

theorem back_mul : (g * h).back = h.back * g.back :=
  map_mul (algebraMap ℂ (Forms V)).mapMatrix (h.frame z).inv (g.frame z).inv

theorem diff_mul : (g * h).diff = g.diff * h.coeff + g.coeff * h.diff := by
  ext i j
  change ExteriorAlgebra.ι ℂ
    (fderiv ℂ (fun t => ((g.frame t).val * (h.frame t).val) i j) z) = _
  simp only [Matrix.mul_apply, Matrix.add_apply, diff, coeff, Matrix.of_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [fderiv_fun_sum (A := fun k t => (g.frame t).val i k * (h.frame t).val k j)
    (u := Finset.univ) (fun k _ =>
    (g.regular i k).differentiableAt.mul (h.regular k j).differentiableAt), map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (g.regular i k).differentiableAt (h.regular k j).differentiableAt,
    map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, add_comm,
    Algebra.commutes ((h.frame z).val k j)]

theorem cycle (B : Mat V) : (g.back * B).trace = (B * g.back).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, back, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Algebra.commutes _ _

end Gauge

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
