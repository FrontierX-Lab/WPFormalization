import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFullCurvature

/-! The rank-four trace formula inside the original real integral, with Chern normalization. -/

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

open Matrix MeasureTheory

def chFactor : ℂ := (Complex.I / (2 * Real.pi)) ^ 9 / (Nat.factorial 9 : ℂ)

theorem chFactor_eq : chFactor = -factor := by
  apply mul_left_cancel₀ (a := (2 * (Real.pi : ℂ) * Complex.I) ^ 9 *
      (Nat.factorial 9 : ℂ)) (by
    have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero
      (mul_ne_zero (by norm_num) h) Complex.I_ne_zero)) (by exact_mod_cast Nat.factorial_ne_zero 9))
  rw [mul_neg,factor_normalization,chFactor,div_eq_mul_inv _ (Nat.factorial 9 : ℂ),
    mul_mul_mul_comm,← mul_pow]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (Nat.factorial 9 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 9
  have he : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (2 * Real.pi)) = -1 := by
    field_simp
    exact Complex.I_sq
  rw [he,mul_inv_cancel₀ hn,mul_one]
  norm_num

def rankPolynomial (A : RealMat (Model d)) : ComplexForms (Model d) :=
  24 * (A^2).trace * (A^7).trace -
    12 * ((A^2).trace^2 - (A^4).trace) * (A^5).trace +
    4 * ((A^2).trace^3 - 3 * (A^2).trace * (A^4).trace + 2 * (A^6).trace) * (A^3).trace -
    ((A^2).trace^4 - 6 * (A^2).trace^2 * (A^4).trace + 3 * (A^4).trace^2 +
      8 * (A^2).trace * (A^6).trace - 6 * (A^8).trace) * A.trace

theorem rank_reduction :
    (U.curvature i z ^ 9).trace =
      (24 : ℂ)⁻¹ • rankPolynomial (U.curvature i z) := by
  rw [rankPolynomial,← RankFour.trace_nine_forms _ (U.curvature_degree i z)]
  have he (t : ComplexForms (Model d)) : 24 * t = (24 : ℂ) • t := by
    rw [Algebra.smul_def,map_ofNat]
  rw [he,inv_smul_smul₀ (by norm_num : (24 : ℂ) ≠ 0)]

open Classical in
def density (F : RealMat (Model d) → ComplexForms (Model d)) (v : RealModel d) : ℝ :=
  if hv : complexify d v ∈ (P i).coordinates.domain then
    (chFactor * readExterior (complexify d ∘ Pi.basisFun ℝ (Fin (2 * d)))
      (F (U.curvature i ⟨_,hv⟩))).re
  else 0

def integrateTrace {N : ℕ} (V : (P).FiniteCover N)
    (F : RealMat (Model d) → ComplexForms (Model d)) : ℝ :=
  ∑ k, ∫ v : RealModel d, (V.normalized (Joint.comparisons st) k).realWeight v *
    U.density (V.piece k).target F v

theorem traceNumber_ninth {N : ℕ} (V : (P).FiniteCover N) :
    U.traceNumber = U.integrateTrace V (fun A => (A ^ 9).trace) := by
  rw [U.traceNumber_eq V,integrateTrace]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : complexify d v ∈ (P (V.piece k).target).coordinates.domain
  · rw [density,dite_eq_left hv,extended_in _ _ _ _ hv,sumTop_full,chFactor_eq]
  rw [density,dite_eq_right hv,extended_out _ _ _ _ hv]
  rfl

theorem traceNumber_lower {N : ℕ} (V : (P).FiniteCover N) :
    U.traceNumber = U.integrateTrace V (fun A => (24 : ℂ)⁻¹ • rankPolynomial A) := by
  rw [U.traceNumber_ninth V,integrateTrace,integrateTrace]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards with v
  unfold density
  split
  · dsimp only
    rw [rank_reduction]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
