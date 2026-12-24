import Papers.WP.Proof.Spectral.Huang.Nonsimple.RecordCoefficientBounds
import Papers.WP.Proof.Spectral.Huang.Nonsimple.ClampedEdgeLengths
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreIntegrable

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset MeasureTheory

lemma actual_retained_coefficient_bounded (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}(p:CarrierPattern k)(n h a R j:ℕ)(hst:3 ≤ 2*h+a+k)(T:ℝ)(hT:0 ≤ T) :
    ∃M:ℝ,0 ≤ M ∧ ∀x:Fin k→ℝ,(∀i,0 ≤ x i) → (∑i,x i) ≤ 2*T →
      |retainedKernelCoefficient G p n h a R j x| ≤ M := by
  classical
  choose M hM hbound using fun r:{r:RetainedRecord p h a R // r.val.outside a ≤ n}=>
    actual_record_coefficient_bounded P G r.val n j hst r.property T hT
  refine ⟨∑r,M r,sum_nonneg (fun r _=>hM r),?_⟩
  intro x hx hxT
  unfold retainedKernelCoefficient
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _=>hbound r x hx hxT))

theorem actual_retained_coefficient_integrable_with_weight {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hw : WeightedEdgeControl A F)(h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)
    (n R j:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hk:1 ≤ k)(hf:HuangTest f T B) :
    Integrable (fun y=>edgeFibre A h a k hs p (F f) T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)) volume := by
  have hst : 3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  obtain ⟨M,hM,hbound⟩ := actual_retained_coefficient_bounded P G p n h a R j hst T hf.1
  obtain ⟨K,hK,hweighted⟩ := hw
  have hmeas := retained_kernel_coefficient_comp_measurable G p (clampedSlots p)
    (clampedSlots_continuous p).measurable (clampedSlots_nonneg p) n h a R j hs
  have hi := (hweighted h a k hs hk p f T B M hf hM
    (fun y=>retainedKernelCoefficient G p n h a R j (clampedSlots p y)) hmeas (by
      intro y hy
      rw [clampedSlots_eq p y hy.1]
      exact hbound _ (fun i=>(p.slotLengths_positive y hy.1 i).le) hy.2)).1
  rw [fibre_weight_clamp A h a k hs p (F f) T (retainedKernelCoefficient G p n h a R j)]
  exact hi

/-- Every literal finite retained coefficient can be integrated against the
same actual fibre. Both signed integrability and the physical support bound
are proved, before finite-sum interchange is used downstream. -/
theorem actual_retained_coefficient_integrable {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(h a k:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)
    (n R j:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hk:1 ≤ k)(hf:HuangTest f T B) :
    Integrable (fun y=>edgeFibre A h a k hs p f T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)) volume := by
  exact actual_retained_coefficient_integrable_with_weight G H A id
    (actual_weighted_fibre_integrable A) h a k hs p n R j f T B hk hf

end WP.V5.Spectral.RetainedProof
