import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCurvatureChange

/-! All homogeneous traces, including the four even factors in the ninth
Newton identity, are invariant on the original genus-four atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix ExteriorAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

theorem Gauge.cycle_real (g : Gauge z) (A : RealMat V) :
    (A * g.backReal).trace = (g.backReal * A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : g.backReal j i = algebraMap ℂ (ComplexForms V) ((g.frame z).inv j i) :=
    holMap.commutes _
  rw [h,Algebra.commutes]

theorem Gauge.conjugate_power (g : Gauge z) (A : RealMat V) (n : ℕ) :
    (g.forwardReal * A * g.backReal) ^ n = g.forwardReal * A ^ n * g.backReal := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mul_one,g.real_cancel]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,← mul_assoc,← mul_assoc,mul_assoc _ g.backReal,
      g.real_cancel',mul_one]
    simp only [mul_assoc]

theorem Gauge.trace_conjugate (g : Gauge z) (A : RealMat V) (n : ℕ) :
    ((g.forwardReal * A * g.backReal) ^ n).trace = (A ^ n).trace := by
  rw [g.conjugate_power,g.cycle_real,← mul_assoc,g.real_cancel',one_mul]

theorem realRestrict_trace (f : V →L[ℂ] V) (A : RealMat V) :
    realRestrict f A.trace = ((realRestrict f).mapMatrix A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum]
  rfl

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

local notation "S" => realRestrict D

theorem trace_power_change (n : ℕ) :
    (U.curvature e.i x ^ n).trace = S (U.curvature e.j y ^ n).trace := by
  rw [U.curvature_change e h,Gauge.trace_conjugate,realRestrict_trace,map_pow]

theorem trace_power_degree (n : ℕ) :
    (U.curvature i z ^ n).trace ∈ ⋀[ℂ]^(2 * n) (Model d →L[ℝ] ℂ) := by
  have hp (k : ℕ) (r s : Fin 4) :
      (U.curvature i z ^ k) r s ∈ ⋀[ℂ]^(2 * k) (Model d →L[ℝ] ℂ) := by
    induction k generalizing r s with
    | zero =>
      rw [pow_zero,exteriorPower,Nat.mul_zero,pow_zero,Matrix.one_apply]
      split
      · exact Submodule.one_le.mp le_rfl
      exact zero_mem _
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply,exteriorPower,Nat.mul_succ,pow_add]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.mul_mem_mul (ih r l) (U.curvature_degree i z l s)
  rw [Matrix.trace]
  exact Submodule.sum_mem _ fun r _ => hp n r r

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
