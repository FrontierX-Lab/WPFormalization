import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinKernel

/-! Complex Stokes on a ring with compact outer support and the induced inner orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ} {f : ℂ → ℂ} {r R : ℝ}
local notation "A" => (fun z : ℂ => ‖z‖) ⁻¹' Ioo r R
local notation "B" => (fun z : ℂ => ‖z‖) ⁻¹' Icc r R
local notation "T" => Ioo (-π) π

theorem spin_radial (θ : ℝ) :
    (rad 1 θ : ℂ) - Complex.I * rad (-Complex.I) θ = Beltrami.unit θ := by
  have hc : Beltrami.unit (-θ) = conj (Beltrami.unit θ) := by
    simp [Beltrami.unit,← Complex.exp_conj]
  simp only [rad,hc,one_mul,Complex.conj_re,Complex.mul_re,Complex.neg_re,Complex.I_re,
    zero_add,zero_mul,Complex.I_im,Complex.conj_im,neg_mul,one_mul,
    Complex.ofReal_neg,mul_neg,sub_neg_eq_add]
  rw [mul_comm,Complex.re_add_im]

theorem spin_flux (hr : 0 < r) (hR : r ≤ R)
    (hs : ∀ z ∈ B, SmoothAt f z) (ho : ∀ θ, f (Beltrami.ray R θ) = 0) :
    (∫ z in A, dz (D₀) f z) =
      ∫ θ in T, -((Beltrami.ray r θ) * f (Beltrami.ray r θ)) / 2 := by
  have hc : IsCompact B := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hz => mem_closedBall_zero_iff.mpr hz.2
  have h₁ (v : ℂ) : IntegrableOn (rd v f) A :=
    (show ContinuousOn (rd v f) B from fun z hz =>
        (rd_smooth (hs z hz) v).continuousAt.continuousWithinAt).integrableOn_compact hc |>.mono_set
      (fun _ hz => ⟨hz.1.le,hz.2.le⟩)
  let g (v : ℂ) (θ : ℝ) := rad v θ • (R • f (Beltrami.ray R θ) - r • f (Beltrami.ray r θ))
  have h₂ (v : ℂ) : IntegrableOn (g v) T := by
    have h (a : ℝ) (ha : a ∈ Icc r R) : Continuous (fun θ => f (Beltrami.ray a θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (hs _ (show ‖Beltrami.ray a θ‖ ∈ Icc r R by
          rwa [ray_norm,abs_of_pos (hr.trans_le ha.1)])).continuousAt.comp
            ((continuous_const (y := a)).smul continuous_unit).continuousAt
    have hh : Continuous (g v) := (continuous_rad v).smul
      (((h R (right_mem_Icc.mpr hR)).const_smul R).sub
        ((h r (left_mem_Icc.mpr hR)).const_smul r))
    exact hh.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he (v : ℂ) : (∫ z in A, rd v f z) = ∫ θ in T, g v θ :=
    WP.Analysis.PlanarRegularity.Beltrami.annulus v hr.le hR fun z hz => (hs z hz).of_le (by simp)
  unfold dz mirror
  dsimp only
  rw [integral_sub ((h₁ 1).const_mul _) ((h₁ (-Complex.I)).const_mul _),
    integral_const_mul,integral_const_mul,he,he,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((h₂ 1).const_mul _) ((h₂ (-Complex.I)).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  simp only [g,ho,smul_zero,zero_sub,Complex.real_smul]
  generalize f (Beltrami.ray r θ) = y
  rw [Beltrami.ray,Complex.real_smul,← spin_radial]
  ring

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
