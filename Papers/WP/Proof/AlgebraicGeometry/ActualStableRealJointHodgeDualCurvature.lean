import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTraceChange

/-! The dual of the Hodge partition connection and its curvature on the actual
genus-four atlas. Both local matrices use the original Hodge frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

private theorem transpose_left (g : Gauge z) (A : RealMat V) :
    (g.forwardReal * A)ᵀ = Aᵀ * g.forwardRealᵀ := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : g.forwardReal j k = algebraMap ℂ (ComplexForms V) ((g.frame z).val j k) :=
    holMap.commutes _
  rw [h,Algebra.commutes]

private theorem transpose_right (g : Gauge z) (A : RealMat V) :
    (A * g.backReal)ᵀ = g.backRealᵀ * Aᵀ := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : g.backReal k i = algebraMap ℂ (ComplexForms V) ((g.frame z).inv k i) :=
    holMap.commutes _
  rw [h,Algebra.commutes]

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def dualA (t u : Model d) : Coeff4 := -(U.localA i z t u)ᵀ

def dualCurvature : RealMat (Model d) := -(U.curvature i z)ᵀ

theorem dual_curvature_value (u v : Model d) (r s : Fin 4) :
    readExterior ![u,v] (U.dualCurvature i z r s) =
      fderiv ℝ (fun t => U.dualA i z t v r s) z.val u -
      fderiv ℝ (fun t => U.dualA i z t u r s) z.val v +
      (U.dualA i z z.val u * U.dualA i z z.val v -
        U.dualA i z z.val v * U.dualA i z z.val u) r s := by
  simp only [dualCurvature,dualA,Matrix.neg_apply,Matrix.transpose_apply,map_neg,
    curvature_value,fderiv_fun_neg,_root_.neg_apply,neg_mul_neg,
    ← Matrix.transpose_mul,Matrix.sub_apply]
  abel

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

local notation "S" => realRestrict D

theorem dual_curvature_change :
    U.dualCurvature e.i x =
      (g).backRealᵀ * (S).mapMatrix (U.dualCurvature e.j y) * (g).forwardRealᵀ := by
  rw [dualCurvature,dualCurvature,U.curvature_change e h,transpose_right,transpose_left,
    map_neg,mul_neg,neg_mul,mul_assoc]
  rfl

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
