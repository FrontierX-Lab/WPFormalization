import Papers.WP.Proof.Geometry.ActualCuspDisk.DensityBound
import Papers.WP.Proof.Analysis.CuspHardy.Complex

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDisk
open Set MeasureTheory

/-- The TRUE new filled-cusp L2 mass is finite on every original C1
finite-energy representative. The exact old Hardy producer supplies its
boundary/energy bound; no new mass-integrability premise is inserted. -/
theorem filled_cusp_L2 (b:ℝ) (hb:0<b) (hbpi:b≤2*Real.pi) (f fp:ℝ→ℂ)
    (hf:∀u:ℝ,0≤u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (0:ℝ)))
    (hEnergy:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioi (0:ℝ))):
    IntegrableOn (fun u:ℝ=>(density b u)^2*‖f u‖^2) (Ioi (0:ℝ)) ∧
    (∫u in Ioi (0:ℝ),(density b u)^2*‖f u‖^2)≤
      2*b*‖f 0‖^2+8*(∫u in Ioi (0:ℝ),‖fp u‖^2):=by
  obtain ⟨hi,hbound⟩:=WP.V5.Spectral.CuspHardy.complex_halfline_cusp_hardy
    b hb f fp hf hfp hEnergy
  have hc:ContinuousOn (fun u:ℝ=>(density b u)^2*‖f u‖^2) (Ioi (0:ℝ)):=by
    intro u hu
    have hu0:0≤u:=le_of_lt hu
    have hd:ContinuousAt (density b) u:=
      (density_smooth_at b u (ne_of_gt (by positivity:0<1+b*u))).continuousAt
    exact ((hd.pow 2).mul ((hf u hu.le).continuousAt.norm.pow 2)).continuousWithinAt
  have hm:∀u∈Ioi (0:ℝ),(density b u)^2*‖f u‖^2≤b^2*‖f u‖^2/(1+b*u)^2:=by
    intro u hu
    have hh:=mul_le_mul_of_nonneg_right (density_square_le_old hb hbpi hu.le) (sq_nonneg ‖f u‖)
    convert hh using 1
    ring
  have hj:IntegrableOn (fun u:ℝ=>(density b u)^2*‖f u‖^2) (Ioi (0:ℝ)):=by
    apply hi.mono' (hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hm u hu
  refine ⟨hj,?_⟩
  exact (integral_mono_ae hj hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hm u hu)).trans hbound

/-- ONE finite fixed disk area bound, independent of the original cusp,
genus, labels or underlying surface. The angular physical period is ONE. -/
theorem filled_cusp_area (b:ℝ) (hb:0<b) (hbpi:b≤2*Real.pi):
    IntegrableOn (fun u:ℝ=>(density b u)^2) (Ioi (0:ℝ)) ∧
      (∫u in Ioi (0:ℝ),(density b u)^2)≤2*b:=by
  have hh:=filled_cusp_L2 b hb hbpi (fun _=>1) (fun _=>0)
    (fun u _=>hasDerivAt_const u (1:ℂ)) continuousOn_const
    (by simp only [norm_zero,zero_pow (by decide:2≠0)];exact integrableOn_zero)
  simpa only [norm_one,one_pow,mul_one,norm_zero,zero_pow (by decide:2≠0),integral_zero,
    mul_zero,add_zero] using hh

end WP.V5.Spectral.CuspDisk
