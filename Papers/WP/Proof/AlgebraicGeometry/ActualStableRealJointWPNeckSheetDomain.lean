import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCollision

/-! A holomorphic double cover of an embedded pair of marked points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

def halfSheet (R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re < R ∧ Complex.cosh z ≠ 1 ∧ Complex.cosh z ≠ -1}

theorem strip_interior {z : ℂ} {R : ℝ} (hz : 0 < z.re) (hr : z.re < R) :
    z ∈ halfSheet R := by
  have hn : Complex.sinh z ≠ 0 := by
    intro he
    have he' : Complex.exp z = Complex.exp (-z) := by
      rw [← Complex.cosh_add_sinh,← Complex.cosh_sub_sinh,he,add_zero,sub_zero]
    have h := congrArg norm he'
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp,Complex.neg_re] at h
    linarith
  refine ⟨hz.le,hr,?_,?_⟩ <;> intro he <;> apply hn <;> apply sq_eq_zero_iff.mp <;>
    rw [Complex.sinh_sq,he] <;> ring

theorem strip_edge {R t : ℝ} (hr : 0 < R) (ht : t ∈ Ioo 0 Real.pi) :
    (t : ℂ) * Complex.I ∈ halfSheet R := by
  have hu := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  have hl := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
  rw [Real.cos_zero] at hu
  rw [Real.cos_pi] at hl
  refine ⟨by simp,by simpa using hr,?_,?_⟩
  · rw [Complex.cosh_mul_I,← Complex.ofReal_cos]
    exact_mod_cast hu.ne
  rw [Complex.cosh_mul_I,← Complex.ofReal_cos]
  exact_mod_cast hl.ne'

theorem strip_bound {R : ℝ} {z : ℂ} (hz : z ∈ halfSheet R) : ‖Complex.cosh z‖ < Real.exp R := by
  have he := Real.exp_lt_exp.mpr hz.2.1
  have he' := Real.exp_lt_exp.mpr ((neg_nonpos.mpr hz.1).trans_lt (hz.1.trans_lt hz.2.1))
  rw [Complex.cosh,norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith


theorem strip_star {R : ℝ} {z w : ℂ} (hz : z ∈ halfSheet R) (hw : 0 < w.re)
    (hw' : w.re < R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1 - t) • w + t • z ∈ halfSheet R := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · simpa using hz
  apply strip_interior
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hw) (mul_nonneg ht.1 hz.1)
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left hw' (sub_pos.mpr hlt),mul_le_mul_of_nonneg_left hz.2.1.le ht.1]

theorem strip_shift {R : ℝ} {z : ℂ} (hz : z ∈ halfSheet R) : z + tw ∈ halfSheet R := by
  have he : (z + tw).re = z.re := by simp
  simp only [halfSheet,Set.mem_ofPred_eq,he,Complex.cosh_periodic z]
  exact hz

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
