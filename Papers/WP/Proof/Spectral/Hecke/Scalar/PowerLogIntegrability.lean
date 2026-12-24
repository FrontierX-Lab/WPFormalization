import Mathlib
/-! Ordinary real comparison argument used by the actual Hecke residual. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory
open scoped Topology

lemma integrableOn_Ici_of_power_log_tail (f:ℝ→ℝ)
    (hf:ContinuousOn f (Ici (0:ℝ))) (C Y:ℝ) (hC:0 ≤ C)
    (hTail:∀y:ℝ,Y ≤ y → |f y| ≤ C*y^(-(3/2:ℝ))*log y) :
    IntegrableOn f (Ici (0:ℝ)) := by
  have hlog : ∀ᶠ y:ℝ in atTop,‖log y‖ ≤ 1*‖y^(1/4:ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlog
  let A := max 1 (max Y N)
  have hA : 0 < A := (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  have hI : IntegrableOn (fun y:ℝ => C*y^(-(5/4:ℝ))) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ) < -1) hA).const_mul C
  have hsub : Ioi A ⊆ Ici (0:ℝ) := fun y hy => hA.le.trans hy.le
  have hfi : AEStronglyMeasurable f (volume.restrict (Ioi A)) :=
    (hf.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hBound : ∀y∈Ioi A,‖f y‖ ≤ C*y^(-(5/4:ℝ)) := by
    intro y hy
    have hyp : 0 < y := hA.trans hy
    have hyY : Y ≤ y := (le_max_left Y N).trans ((le_max_right 1 (max Y N)).trans hy.le)
    have hyN : N ≤ y := (le_max_right Y N).trans ((le_max_right 1 (max Y N)).trans hy.le)
    have hl := hN y hyN
    simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hyp (1/4:ℝ)),one_mul] at hl
    have hLogBound : log y ≤ y^(1/4:ℝ) := (le_abs_self _).trans hl
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C*y^(-(3/2:ℝ))*log y := hTail y hyY
      _ ≤ C*y^(-(3/2:ℝ))*y^(1/4:ℝ) := mul_le_mul_of_nonneg_left hLogBound (by positivity)
      _ = C*y^(-(5/4:ℝ)) := by rw [mul_assoc,←rpow_add hyp];norm_num
  have hFI : IntegrableOn f (Ioi A) := hI.mono' hfi (ae_restrict_mem measurableSet_Ioi |>.mono hBound)
  exact integrableOn_Ici_iff_integrableAtFilter_atTop.mpr
    ⟨⟨Ioi A,Ioi_mem_atTop A,hFI⟩,hf.locallyIntegrableOn measurableSet_Ici⟩

end WP.V5.Spectral.HeckeScalarProof
