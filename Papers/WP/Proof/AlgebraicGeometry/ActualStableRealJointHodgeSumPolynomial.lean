import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSumCurvature
import Mathlib.Tactic.NoncommRing

/-! A linear combination of the four even traces of the direct-sum curvature.
Each coefficient has the complementary degree on the genus-four space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix

private theorem regroup {R : Type} [Ring R] (a b c d e f g h : R) :
    24 * b * g - 12 * (b ^ 2 - d) * e + 4 * (b ^ 3 - 3 * b * d + 2 * f) * c -
      (b ^ 4 - 6 * b ^ 2 * d + 3 * d ^ 2 + 8 * b * f - 6 * h) * a =
    b * (24 * g - 12 * b * e + 4 * (b ^ 2 - 3 * d) * c -
      (b ^ 3 - 6 * b * d + 8 * f) * a) +
    d * (12 * e - 3 * d * a) + f * (8 * c) + h * (6 * a) := by
  noncomm_ring

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def coeffSeven (A : RealMat (Model d)) : ComplexForms (Model d) :=
  24 * (A ^ 7).trace - 12 * (A ^ 2).trace * (A ^ 5).trace +
    4 * ((A ^ 2).trace ^ 2 - 3 * (A ^ 4).trace) * (A ^ 3).trace -
    ((A ^ 2).trace ^ 3 - 6 * (A ^ 2).trace * (A ^ 4).trace + 8 * (A ^ 6).trace) * A.trace

def coeffFive (A : RealMat (Model d)) : ComplexForms (Model d) :=
  12 * (A ^ 5).trace - 3 * (A ^ 4).trace * A.trace

def sumPolynomial (A : RealMat (Model d)) (B : RealMat8 (Model d)) : ComplexForms (Model d) :=
  (B ^ 2).trace * coeffSeven A + (B ^ 4).trace * coeffFive A +
  (B ^ 6).trace * (8 * (A ^ 3).trace) + (B ^ 8).trace * (6 * A.trace)

theorem sumPolynomial_eq :
    sumPolynomial (U.curvature i z) (U.sumCurvature i z) =
      (2 : ℂ) • rankPolynomial (U.curvature i z) := by
  rw [sumPolynomial,U.sumCurvature_even i z (show Even 2 by decide),
    U.sumCurvature_even i z (show Even 4 by decide),
    U.sumCurvature_even i z (show Even 6 by decide),
    U.sumCurvature_even i z (show Even 8 by decide),rankPolynomial,regroup]
  simp only [smul_mul_assoc,smul_add,coeffSeven,coeffFive]

theorem sum_reduction :
    (U.curvature i z ^ 9).trace = (48 : ℂ)⁻¹ •
      sumPolynomial (U.curvature i z) (U.sumCurvature i z) := by
  rw [sumPolynomial_eq,rank_reduction,smul_smul]
  norm_num

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

local notation "S" => realRestrict D

theorem sumPolynomial_change :
    sumPolynomial (U.curvature e.i x) (U.sumCurvature e.i x) =
      S (sumPolynomial (U.curvature e.j y) (U.sumCurvature e.j y)) := by
  have ht : (U.curvature e.i x).trace = S (U.curvature e.j y).trace := by
    simpa only [pow_one] using U.trace_power_change e h 1
  simp only [sumPolynomial,coeffSeven,coeffFive,ht,U.trace_power_change e h,
    U.sumCurvature_trace_change e h,map_mul,map_add,map_sub,map_pow,map_ofNat]

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
