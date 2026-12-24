import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.Coefficient
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.NativeQuadraticWaistProof
  MeasureTheory Set Real
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- True uniform bound and physical support of the SAME native fibre.
The existing pointwise Huang3.24/3.25 input suffices; no FN/class MI appears. -/
theorem native_filling_bound_and_support {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc:ClassicalWPSource Bsrc)(Dsrc:ClassicalBorderedWPSource Wsrc A.bordered)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    ∃M:ℝ,0 ≤ M ∧ (∀s,|nativeTwoCuspFilling G A hs f T s| ≤ M) ∧
      ∀s,s ≤ 0 ∨ 2*T<s→nativeTwoCuspFilling G A hs f T s=0 := by
  have native_filling_zero_nonpositive (s:ℝ)(hs0:s ≤ 0) :
      nativeTwoCuspFilling G A hs f T s=0 := by
    unfold nativeTwoCuspFilling huangCarrierFibre
    rw [dite_eq_right (by
      intro hx
      exact (not_lt_of_ge hs0) (hx (0:Fin 1)))]
  obtain ⟨K,hK,hc⟩:=Classical.actual_normal_bordered_intrinsic_fibre G H A Bsrc Wsrc Dsrc
  let M:=K*(1+T)*exp T*B
  have hT:=hf.1
  have hB:=hf.2.1
  have hK0:0 ≤ K := by linarith
  have hM:0 ≤ M := by dsimp [M];positivity
  have hm:(carrierComplexity 0 2 1:ℝ)=1 := by unfold carrierComplexity;norm_num
  refine ⟨M,hM,?_,?_⟩
  · intro s
    by_cases hs0:s ≤ 0
    · rw [native_filling_zero_nonpositive s hs0,abs_zero]
      exact hM
    · have hh:0<s := lt_of_not_ge hs0
      have hb:=(hc 0 2 1 hs (by decide) (fun _:Fin 1=>s) (fun _=>hh) f T B hf).1
      rw [hm,mul_one] at hb
      exact hb
  · intro s hsout
    rcases hsout with hs0|hsT
    · exact native_filling_zero_nonpositive s hs0
    · by_cases hs0:s ≤ 0
      · exact native_filling_zero_nonpositive s hs0
      · have hh:0<s := lt_of_not_ge hs0
        exact (hc 0 2 1 hs (by decide) (fun _:Fin 1=>s) (fun _=>hh) f T B hf).2.1
          (by simpa only [Fin.sum_univ_one] using hsT)

/-- Actual weighted native fibre is globally integrable, by an honest
finite interval bound/support and actual family measurability. -/
theorem weighted_native_filling_integrable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc:ClassicalWPSource Bsrc)(Dsrc:ClassicalBorderedWPSource Wsrc A.bordered)
    (hs:Stable 0 (2+1))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    Integrable (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A hs f T s) volume := by
  obtain ⟨M,hM,hbound,hzero⟩:=native_filling_bound_and_support G H A Bsrc Wsrc Dsrc hs f T B hf
  have hT:=hf.1
  have hm:Measurable (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A hs f T s) :=
    (by fun_prop : Measurable (fun s:ℝ=>sinh (s/2)/(4*Real.pi^2))).mul
      (native_filling_measurable G A hs f T B hf)
  have interval_bound (F:ℝ→ℝ)(hF:Measurable F)(a b V:ℝ)
      (hz:∀s,s∉Icc a b→F s=0)(hb:∀s∈Icc a b,‖F s‖ ≤ V) : Integrable F volume := by
    have hsupp:Function.support F⊆Icc a b := by
      intro s hs
      by_contra hn
      exact hs (hz s hn)
    apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
    apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top hF.aestronglyMeasurable.restrict V
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hb s hs
  apply interval_bound _ hm 0 (2*T) ((sinh T/(4*Real.pi^2))*M)
  · intro s hsout
    have ho:s<0 ∨ 2*T<s := by simpa only [mem_Icc,not_and_or,not_le] using hsout
    have hz:=hzero s (ho.imp (fun h=>h.le) id)
    rw [hz,mul_zero]
  · intro s hsI
    have hw0:0 ≤ sinh (s/2)/(4*Real.pi^2) := by
      apply div_nonneg (sinh_nonneg_iff.mpr (by linarith [hsI.1]))
      positivity
    have hwT:0 ≤ sinh T/(4*Real.pi^2) := by
      apply div_nonneg (sinh_nonneg_iff.mpr hT)
      positivity
    have hw:sinh (s/2)/(4*Real.pi^2) ≤ sinh T/(4*Real.pi^2) :=
      div_le_div_of_nonneg_right (sinh_le_sinh.mpr (by linarith [hsI.2])) (by positivity)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw0]
    exact mul_le_mul hw (hbound s) (abs_nonneg _) hwT


end WP.V5.Spectral.NormalQuadraticWaist
