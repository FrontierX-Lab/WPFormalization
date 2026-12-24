import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeGlobalTop

/-! The normalized ninth trace paired by the original compact genus-four functional. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

open MeasureTheory

/-- The weight differentials occupy the first nine slots. -/
def factor : ℂ := ((2 * Real.pi * Complex.I) ^ 9 * (Nat.factorial 9 : ℂ))⁻¹

theorem factor_normalization :
    (2 * Real.pi * Complex.I) ^ 9 * (Nat.factorial 9 : ℂ) * factor = 1 := by
  rw [factor,mul_inv_cancel₀]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)) (by exact_mod_cast Nat.factorial_ne_zero 9)

def traceClass : Joint.Top st :=
  ((Joint.charts st).C.exactForms 18).mkQ (U.traceClosed factor)

def traceNumber : ℝ := Joint.actualPair st U.traceClass

/-- Any integration cover can be used here, independently of the framed cover in the trace. -/
theorem traceNumber_eq {N : ℕ} (V : (P).FiniteCover N) :
    U.traceNumber =
      ∑ k, ∫ v : RealModel d, (V.normalized (Joint.comparisons st) k).realWeight v *
        U.extended (V.piece k).target factor (complexify d v)
          (complexify d ∘ Pi.basisFun ℝ (Fin (2 * d))) := by
  refine (Joint.actual_pair_mk st V (U.traceClosed factor)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg ((V.normalized (Joint.comparisons st) k).realWeight v * ·)
    (U.traceClosed_apply (V.piece k).target factor v (Pi.basisFun ℝ (Fin (2 * d))))

theorem traceNumber_framed :
    U.traceNumber =
      ∑ k, ∫ v : RealModel d,
        (U.cover.normalized (Joint.comparisons st) k).realWeight v *
        U.extended (U.piece k).target factor (complexify d v)
          (complexify d ∘ Pi.basisFun ℝ (Fin (2 * d))) :=
  U.traceNumber_eq U.cover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
