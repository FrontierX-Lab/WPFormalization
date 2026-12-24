import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeDualCurvature
import Mathlib.Data.Matrix.Block

/-! The curvature on the direct sum of the Hodge bundle and its dual.
The odd traces vanish and each even trace is twice the original trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev RealMat8 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ComplexForms V)

def doubled (A : RealMat V) : RealMat8 V := fromBlocks A 0 0 (-Aᵀ)

theorem doubled_trace (A : RealMat V) (n : ℕ) :
    (doubled A ^ n).trace = (A ^ n).trace + ((-Aᵀ) ^ n).trace := by
  rw [doubled,fromBlocks_diagonal_pow,Matrix.trace,Fintype.sum_sum_type]
  rfl

theorem transpose_curvature_power (A : RealMat V)
    (h : ∀ i j, A i j ∈ ⋀[ℂ]^2 (V →L[ℝ] ℂ)) (n : ℕ) :
    Aᵀ ^ n = (A ^ n)ᵀ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,transpose_one]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ' A]
    ext i j
    simp only [Matrix.transpose_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ =>
      Subalgebra.mem_center_iff.mp (RankFour.central (h j k)) _

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def sumCurvature : RealMat8 (Model d) :=
  fromBlocks (U.curvature i z) 0 0 (U.dualCurvature i z)

theorem sumCurvature_odd {n : ℕ} (hn : Odd n) :
    (U.sumCurvature i z ^ n).trace = 0 := by
  change (doubled (U.curvature i z) ^ n).trace = 0
  rw [doubled_trace,hn.neg_pow,transpose_curvature_power _ (U.curvature_degree i z),
    trace_neg,trace_transpose,add_neg_cancel]

theorem sumCurvature_even {n : ℕ} (hn : Even n) :
    (U.sumCurvature i z ^ n).trace = (2 : ℂ) • (U.curvature i z ^ n).trace := by
  change (doubled (U.curvature i z) ^ n).trace = _
  rw [doubled_trace,hn.neg_pow,transpose_curvature_power _ (U.curvature_degree i z),
    trace_transpose,two_smul]

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

local notation "S" => realRestrict D

theorem sumCurvature_change :
    U.sumCurvature e.i x =
      fromBlocks (g).forwardReal 0 0 (g).backRealᵀ *
        (S).mapMatrix (U.sumCurvature e.j y) *
      fromBlocks (g).backReal 0 0 (g).forwardRealᵀ := by
  have hh : (S).mapMatrix (U.sumCurvature e.j y) =
      fromBlocks ((S).mapMatrix (U.curvature e.j y)) 0 0
        ((S).mapMatrix (U.dualCurvature e.j y)) := by
    ext (r|r) (s|s) <;> simp [sumCurvature,AlgHom.mapMatrix_apply]
  rw [hh,sumCurvature,U.curvature_change e h,U.dual_curvature_change e h]
  simp only [fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add]

theorem sumCurvature_trace_change (n : ℕ) :
    (U.sumCurvature e.i x ^ n).trace = S (U.sumCurvature e.j y ^ n).trace := by
  rcases Nat.even_or_odd n with hn|hn
  · rw [sumCurvature_even _ _ _ hn,sumCurvature_even _ _ _ hn,map_smul,U.trace_power_change e h]
  rw [sumCurvature_odd _ _ _ hn,sumCurvature_odd _ _ _ hn,map_zero]

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
