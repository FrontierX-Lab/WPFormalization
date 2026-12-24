import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceRemainder

/-! Green duality for a differential with one isolated zero or pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open Physical.Holonomy.Goldman.Periods.Filling
open Plane

namespace Surface.Genus
variable {f g w : ℂ → ℝ} {z : ℂ} {r : ℝ}

variable {u : ℂ → ℂ} {m : ℝ}

theorem remainder_regular (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (hz : z ≠ 0) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (remainder u f m) z :=
  ((log_smooth hu hn).sub hf).sub (contDiffAt_const.smul (log_square_smooth hz))

theorem remainder_laplacian (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (hz : z ≠ 0) (hf : ContDiffAt ℝ ∞ f z) (hh : Δ f z = 4 * Real.exp (f z)) :
    dd (remainder u f m) z = Real.exp (f z) / π := by
  have ha : HarmonicAt (logValue u) z :=
    Relative.log_unit hu hn (Eventually.of_forall fun _ => rfl)
  have hb : HarmonicAt (m • logSquare) z :=
    (show HarmonicAt logSquare z from Relative.log_unit (g := id) analyticAt_id hz
      (Eventually.of_forall fun w => by rw [id_eq, Complex.normSq_eq_norm_sq, logSquare]))
      |>.const_smul
  have hs : ContDiffAt ℝ ∞ (m • logSquare) z :=
    contDiffAt_const.smul (log_square_smooth hz)
  have h := plane_lap (remainder_regular (m := m) hu hn hz hf)
  erw [remainder, (((log_smooth hu hn).sub hf).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub (hs.of_le (by simp)),
    ((log_smooth hu hn).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub
      (hf.of_le (by simp)), ha.2.eq_of_nhds, hb.2.eq_of_nhds, hh] at h
  apply (eq_div_iff Real.pi_ne_zero).mpr
  change dd (logValue u - f - m • logSquare) z * π = _
  linarith

theorem adjust_integral (hw : FibreIntegral.Test w) (hm : m = 0 ∨ w =ᶠ[𝓝 0] 1)
    (hi : IntegrableOn (remainder u f m) (tsupport w))
    (hj : Integrable (fun z => remainder u f m z * dd w z)) :
    IntegrableOn (logValue u - f) (tsupport w) ∧
    (∫ z, remainder u f m z * dd w z) = (∫ z, (logValue u - f) z * dd w z) + m := by
  rcases hm with rfl | h
  · simpa [remainder] using hi
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport w) from hw.compact).isBounded
    |>.subset_ball_lt 0 (0 : ℂ)
  have hk := ((log_integrable R).mono_set hR.2).smul m
  have he : logValue u - f = remainder u f m + m • logSquare := (sub_add_cancel _ _).symm
  refine ⟨he.symm ▸ hi.add hk, ?_⟩
  obtain ⟨ht, hv⟩ := log_mass hw h
  have he' : (fun z => (logValue u - f) z * dd w z) =
      fun z => remainder u f m z * dd w z + m * (logSquare z * dd w z) := by
    funext z
    rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [he', integral_add hj (ht.const_mul _), integral_const_mul, hv]
  ring

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
