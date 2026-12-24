import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetProduct

/-! Schwarz–Pick gives the displacement bound from the width of the opened strip. -/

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

open Axial

def stripMap (a : ℝ) (z : ℍ) : ℂ := a * (Real.pi + Complex.I * Complex.log (z : ℂ))

theorem stripMap_range {a : ℝ} (ha : 0 < a) (z : ℍ) :
    0 < (stripMap a z).re ∧ (stripMap a z).re < a * Real.pi := by
  have hz : 0 < (Complex.log (z : ℂ)).im := by
    rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le)
      (fun he => z.im_pos.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  have ht : (Complex.log (z : ℂ)).im < Real.pi := by
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (Or.inr z.im_ne_zero)
  simp only [stripMap,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero,zero_sub,← sub_eq_add_neg]
  exact ⟨mul_pos ha (sub_pos.mpr ht),mul_lt_mul_of_pos_left (sub_lt_self _ hz) ha⟩

theorem stripMap_smooth (a : ℝ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (stripMap a) := by
  intro z
  have hg : ContDiffAt ℂ ∞ (fun w : ℂ => (a : ℂ) * (Real.pi + Complex.I * Complex.log w))
      (z : ℂ) := contDiffAt_const.mul (contDiffAt_const.add
        (contDiffAt_const.mul (Complex.contDiffAt_log z.mem_slitPlane)))
  exact hg.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)

theorem stripMap_period {a : ℝ} (ha : 0 < a) (z : ℍ) :
    stripMap a (Axial.diagonal (2 * Real.pi / a) • z) = stripMap a z + tw := by
  let b := 2 * Real.pi / a
  have hx : (z : ℂ) ≠ 0 := fun hz => z.im_ne_zero (congrArg Complex.im hz)
  have hg : ((Axial.diagonal b • z : ℍ) : ℂ) = (Real.exp b : ℂ) * z := by
    rw [diagonal_smul,UpperHalfPlane.coe_pos_real_smul,Complex.real_smul]
  unfold stripMap
  rw [hg,Complex.log_ofReal_mul (Real.exp_pos b) hx,Real.log_exp]
  unfold b
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem strip_length {a : ℝ} (ha : 0 < a) {d : PSL2} {H : ℂ → ℍ}
    (hh : ∀ z : ℂ, 0 < z.re → z.re < a * Real.pi → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z)
    (he : ∀ z ∈ halfSheet (a * Real.pi), H (z + tw) = d • H z) :
    physicalLength d ≤ 2 * Real.pi / a := by
  apply annulus_length (by positivity) (H := H ∘ stripMap a)
  · intro z
    obtain ⟨h₁,h₂⟩ := stripMap_range ha z
    exact (hh _ h₁ h₂).comp z (stripMap_smooth a z)
  intro z
  obtain ⟨h₁,h₂⟩ := stripMap_range ha z
  simp only [Function.comp_apply,stripMap_period ha z,he _ (strip_interior h₁ h₂)]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
