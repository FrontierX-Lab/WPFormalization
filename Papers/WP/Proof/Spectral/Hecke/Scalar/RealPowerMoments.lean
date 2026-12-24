import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTailEstimate

/-! Source appQa line240: arbitrary REAL p>1, on the literal actual profile.
No integrability, moment estimate, spectral comparison or limit is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeTailMomentProof
open Set Filter Real MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.HeckeScalarProof
open scoped Topology

theorem actual_edge_profile_rpow_integrable (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun y : ℝ => edgeProfile y ^ p) (Ici 0) := by
  obtain ⟨C,hC,hUpper⟩ := actual_edge_profile_majorant
  have hCont : ContinuousOn (fun y : ℝ => edgeProfile y ^ p) (Ici 0) :=
    edgeProfile_continuousOn.rpow_const (fun y hy => Or.inl (edgeProfile_bounds y hy).1.ne')
  have hI : IntegrableOn (fun y : ℝ => C ^ p * (1 + y) ^ (-p)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    change Integrable (fun y : ℝ => C ^ p * (1 + y) ^ (-p)) (volume.restrict (Ioi 0))
    simpa only [add_comm] using
      (integrableOn_add_rpow_Ioi_of_lt (a := -p) (c := 0) (m := 1)
        (by linarith) (by norm_num)).const_mul (C ^ p)
  apply hI.mono' (hCont.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  have hden : 0 < 1 + y := by linarith [show 0 ≤ y from hy]
  rw [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos (edgeProfile_bounds y hy).1 p)]
  calc
    edgeProfile y ^ p ≤ (C / (1 + y)) ^ p :=
      rpow_le_rpow (edgeProfile_bounds y hy).1.le (hUpper y hy) (by linarith)
    _ = C ^ p * (1 + y) ^ (-p) := by
      rw [div_rpow hC.le hden.le p,rpow_neg hden.le]
      rfl

end WP.V5.Spectral.HeckeTailMomentProof
