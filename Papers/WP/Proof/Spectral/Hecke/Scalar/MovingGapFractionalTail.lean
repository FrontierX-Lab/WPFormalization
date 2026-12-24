import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The layer-cake estimate used for the fractional moment in (16.8). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.HeckeScalarProof

open Set MeasureTheory Real Filter
open scoped ENNReal Topology

/-- An actual additive tail error contributes only the maximum possible
fractional moment, while the inverse-threshold term gives the exact tail
power `K^(p-1)`. -/
theorem fractional_moment_tail_of_inverse_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (B K p A ε : ℝ) (hB : 0 ≤ B) (hK : 1 ≤ K) (hp : 0 < p) (hp1 : p < 1)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hBounds : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ B)
    (hTail : ∀ t ∈ Icc K B, μ.real {ω | t ≤ Y ω} ≤ A/t+ε) :
    (∫ ω in {ω | K < Y ω}, (Y ω)^p ∂μ) ≤ A/(1-p)*K^(p-1)+ε*B^p := by
  let E := {ω | K < Y ω}
  let ν := μ.restrict E
  have hE : MeasurableSet E := measurableSet_lt measurable_const hY
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  by_cases hKB : K ≤ B
  · let a := K^p
    let b := B^p
    have ha : 0 < a := rpow_pos_of_pos hK₀ _
    have hab : a ≤ b := rpow_le_rpow hK₀.le hKB hp.le
    have hb : 0 < b := ha.trans_le hab
    let Z (ω : Ω) := (Y ω)^p
    have hZ : Measurable Z := hY.pow_const p
    have hZB (ω : Ω) : 0 ≤ Z ω ∧ Z ω ≤ b :=
      ⟨rpow_nonneg (hBounds ω).1 _,rpow_le_rpow (hBounds ω).1 (hBounds ω).2 hp.le⟩
    have hZI : Integrable Z ν := by
      apply Integrable.of_bound hZ.aestronglyMeasurable b
      exact Eventually.of_forall fun ω => by simpa only [norm_eq_abs,abs_of_nonneg (hZB ω).1] using (hZB ω).2
    let T (t : ℝ) := ν.real {ω | t < Z ω}
    have hTI : ∫ ω,Z ω ∂ν = ∫ t in Ioi (0:ℝ), T t :=
      hZI.integral_eq_integral_meas_lt (Eventually.of_forall fun ω => (hZB ω).1)
    have hTmeas : Measurable T := Antitone.measurable (fun _ _ h => measureReal_mono (fun _ h' => h.trans_lt h'))
    have hLow (t : ℝ) : T t ≤ A/K+ε := by
      have hm : MeasurableSet {ω | t < Z ω} := measurableSet_lt measurable_const hZ
      dsimp only [T,ν]
      rw [measureReal_def,Measure.restrict_apply hm]
      have hsub : {ω | t < Z ω} ∩ E ⊆ {ω | K ≤ Y ω} := fun ω h => show K ≤ Y ω from (show K < Y ω from h.2).le
      exact (measureReal_mono (μ:=μ) hsub).trans (hTail K ⟨le_rfl,hKB⟩)
    have hHigh (t : ℝ) (ht : a < t) (htb : t ≤ b) : T t ≤ A*t^(-(1/p))+ε := by
      have ht₀ := ha.trans ht
      let r := t^(1/p)
      have hr₀ : 0 < r := rpow_pos_of_pos ht₀ _
      have hpInv : 0 < 1/p := one_div_pos.mpr hp
      have he : r^p=t := by
        dsimp only [r]
        rw [← rpow_mul ht₀.le,one_div_mul_cancel hp.ne',rpow_one]
      have hkr : K ≤ r := by
        by_contra! hh
        have h := rpow_lt_rpow hr₀.le hh hp
        rw [he] at h
        exact (not_lt_of_ge h.le) ht
      have hrB : r ≤ B := by
        by_contra! hh
        have h := rpow_lt_rpow hB hh hp
        rw [he] at h
        exact (not_lt_of_ge htb) h
      have hsub : {ω | t < Z ω} ⊆ {ω | r ≤ Y ω} := by
        intro ω hω
        by_contra h
        have hy : Y ω < r := lt_of_not_ge (show ¬r ≤ Y ω from h)
        have he' := rpow_lt_rpow (hBounds ω).1 hy hp
        rw [he] at he'
        exact (not_lt_of_ge he'.le) hω
      have hm : ν.real {ω | t < Z ω} ≤ μ.real {ω | t < Z ω} :=
        ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
      calc
        _ ≤ μ.real {ω | r ≤ Y ω} := hm.trans (measureReal_mono hsub)
        _ ≤ A/r+ε := hTail r ⟨hkr,hrB⟩
        _ = _ := by dsimp only [r]; rw [div_eq_mul_inv,rpow_neg ht₀.le]
    have hZero (t : ℝ) (ht : b ≤ t) : T t = 0 := by
      have he : {ω | t < Z ω} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact (not_lt_of_ge ((hZB ω).2.trans ht)) h
      change ν.real {ω | t < Z ω} = 0
      rw [he,measureReal_empty]
    let L := (Ioc 0 a).indicator (fun _ : ℝ => A/K)
    let H := (Ioi a).indicator (fun t : ℝ => A*t^(-(1/p)))
    let F := (Ioc 0 b).indicator (fun _ : ℝ => ε)
    have hFin (q : ℝ) : volume (Ioc (0:ℝ) q) ≠ ⊤ :=
      ((measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ:=volume))).ne
    have hiL : Integrable L volume := (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := hFin a))
    have hiF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := hFin b))
    have hpExp : -(1/p) < (-1:ℝ) := by
      have h : (1:ℝ)<1/p := (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hp1)
      linarith
    have hiH : Integrable H volume := (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt hpExp ha).const_mul A)
    have hu (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : T t ≤ L t+H t+F t := by
      have hLn : 0 ≤ L t := indicator_nonneg (fun _ _ => div_nonneg hA hK₀.le) _
      have hHn : 0 ≤ H t := indicator_nonneg (fun _ h => mul_nonneg hA (rpow_nonneg (ha.trans h).le _)) _
      have hFn : 0 ≤ F t := indicator_nonneg (fun _ _ => hε) _
      by_cases htb : b ≤ t
      · rw [hZero t htb]
        exact add_nonneg (add_nonneg hLn hHn) hFn
      have hFt : F t=ε := indicator_of_mem (show t ∈ Ioc (0:ℝ) b from ⟨ht,le_of_not_ge htb⟩) _
      by_cases hta : t ≤ a
      · have hLt : L t=A/K := indicator_of_mem (show t ∈ Ioc (0:ℝ) a from ⟨ht,hta⟩) _
        rw [hLt,hFt]
        linarith only [hLow t,hHn]
      · have hHt : H t=A*t^(-(1/p)) := indicator_of_mem (lt_of_not_ge hta) _
        rw [hHt,hFt]
        linarith only [hHigh t (lt_of_not_ge hta) (le_of_not_ge htb),hLn]
    have hI : IntegrableOn T (Ioi (0:ℝ)) := by
      refine ((hiL.add hiH).add hiF).integrableOn.mono' hTmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change ‖T t‖ ≤ L t+H t+F t
      rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ T t from measureReal_nonneg)]
      exact hu t ht
    have hLI : (∫ t in Ioi (0:ℝ), L t) = (A/K)*a := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset (Ioc_subset_Ioi_self),
        setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ha.le,mul_comm]
    have hFI : (∫ t in Ioi (0:ℝ), F t) = ε*b := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset (Ioc_subset_Ioi_self),
        setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hb.le,mul_comm]
    have hHI : (∫ t in Ioi (0:ℝ), H t) = (A*p/(1-p))*K^(p-1) := by
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha.le),
        integral_const_mul,integral_Ioi_rpow_of_lt hpExp ha]
      dsimp only [a]
      rw [← rpow_mul hK₀.le]
      have h : p*(-(1/p)+1)=p-1 := by
        field_simp [hp.ne']
        ring
      rw [h]
      have hd : -(1/p)+1 = -(1-p)/p := by
        field_simp [hp.ne']
        ring
      rw [hd]
      field_simp [hp.ne', (sub_pos.mpr hp1).ne']
    change (∫ ω,Z ω ∂ν) ≤ _
    rw [hTI]
    calc
      _ ≤ ∫ t in Ioi (0:ℝ),L t+H t+F t :=
        setIntegral_mono_on hI ((hiL.add hiH).add hiF).integrableOn measurableSet_Ioi hu
      _ = _ := by
        let v := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
        have he₁ := integral_add (μ := v) (f := fun t => L t+H t) (g := F)
          (hiL.add hiH).integrableOn hiF.integrableOn
        have he₂ := integral_add (μ := v) (f := L) (g := H) hiL.integrableOn hiH.integrableOn
        change (∫ t,L t+H t+F t ∂v) = _
        rw [he₁,he₂,hLI,hHI,hFI]
        have he : (A/K)*a = A*K^(p-1) := by
          dsimp only [a]
          rw [rpow_sub hK₀,rpow_one]
          ring
        rw [he]
        dsimp only [b]
        have hp' : 1-p ≠ 0 := (sub_pos.mpr hp1).ne'
        field_simp
        ring
  · have he : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h =>
      (not_le_of_gt h) ((hBounds ω).2.trans (le_of_not_ge hKB))
    change (∫ ω in E,(Y ω)^p ∂μ) ≤ _
    rw [he,setIntegral_empty]
    positivity

end WP.V5.Spectral.HeckeScalarProof
