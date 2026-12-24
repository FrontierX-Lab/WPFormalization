import Papers.WP.Proof.Local.SourceSignedCutIntegral.Kernel

/-! A finite signed decomposition with genuine global NN finiteness.
The actual source consumer supplies the finiteness internally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.SignedCutIntegral

/-- No default Bochner zero is used: both real parts and their difference
are integrable on EVERY component of the finite dependent measure family. -/
theorem finite_NN_signed_parts {ι:Type*}[Fintype ι]
    {X:ι→Type*}[∀i,MeasurableSpace (X i)](mu:∀i,Measure (X i))
    (fp fn:∀i,X i→ℝ≥0∞)(hp:∀i,Measurable (fp i))(hn:∀i,Measurable (fn i))
    (hpf:(∑i,∫⁻x,fp i x ∂mu i)≠⊤)(hnf:(∑i,∫⁻x,fn i x ∂mu i)≠⊤) :
    (∀i,Integrable (fun x=>(fp i x).toReal-(fn i x).toReal) (mu i)) ∧
      (∑i,∫⁻x,fp i x ∂mu i).toReal-(∑i,∫⁻x,fn i x ∂mu i).toReal=
        ∑i,∫x,(fp i x).toReal-(fn i x).toReal ∂mu i := by
  have hP(i:ι):(∫⁻x,fp i x ∂mu i)≠⊤:=ENNReal.sum_ne_top.mp hpf i (Finset.mem_univ i)
  have hN(i:ι):(∫⁻x,fn i x ∂mu i)≠⊤:=ENNReal.sum_ne_top.mp hnf i (Finset.mem_univ i)
  have hIP(i:ι):Integrable (fun x=>(fp i x).toReal) (mu i):=
    integrable_toReal_of_lintegral_ne_top (hp i).aemeasurable (hP i)
  have hIN(i:ι):Integrable (fun x=>(fn i x).toReal) (mu i):=
    integrable_toReal_of_lintegral_ne_top (hn i).aemeasurable (hN i)
  refine ⟨fun i=>(hIP i).sub (hIN i),?_⟩
  rw [ENNReal.toReal_sum (fun i _=>hP i),ENNReal.toReal_sum (fun i _=>hN i),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [integral_sub (hIP i) (hIN i),integral_toReal (hp i).aemeasurable (ae_lt_top (hp i) (hP i)),
    integral_toReal (hn i).aemeasurable (ae_lt_top (hn i) (hN i))]

end WP.V5.SignedCutIntegral
