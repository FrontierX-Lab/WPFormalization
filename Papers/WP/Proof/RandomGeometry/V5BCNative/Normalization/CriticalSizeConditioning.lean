import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.FiniteCoefficientPositivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.SizeAtom
import Mathlib.Probability.ConditionalProbability

/-! Exact fixed-size conditioning for the SAME actual critical angle-cell law.
The proof is finite positive measure algebra, independent of critical mass one. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP CoefficientRoot Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory

lemma actual_critical_size_restriction (θ:ℝ) (N:ℕ) :
    (criticalTreeMeasure θ).restrict {t:FiniteTree | t.1.numLeaves=N} =
      ((ENNReal.ofReal (Fcrit θ))⁻¹*ENNReal.ofReal xiCrit^N) •
        Measure.sum (fun s:Shape=>if s.numLeaves=N then
          (cellMeasure θ s).map (Sigma.mk s) else 0) := by
  classical
  let A:Set FiniteTree:={t | t.1.numLeaves=N}
  have hA:MeasurableSet A:=measurableSet_nonrootSize N
  ext B hB
  rw [Measure.restrict_apply hB,criticalTreeMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.sum_apply _ (hB.inter hA),Measure.smul_apply,smul_eq_mul,
    Measure.sum_apply _ hB,mul_assoc]
  congr 1
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) (hB.inter hA)]
  by_cases hs:s.numLeaves=N
  · have hpre:Sigma.mk s ⁻¹' A=univ:=by ext x;simp only [A,mem_preimage,mem_ofPred_eq,hs,mem_univ]
    simp only [hs,↓reduceIte,preimage_inter,hpre,inter_univ]
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hB]
  · have hpre:Sigma.mk s ⁻¹' A=∅:=by ext x;simp only [A,mem_preimage,mem_ofPred_eq,hs,mem_empty_iff_false]
    simp [hs,preimage_inter,hpre]

lemma actual_fixedSize_is_critical_conditioning (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) :
    (criticalTreeMeasure θ)[|{t:FiniteTree | t.1.numLeaves=N}]=fixedSizeTreeMeasure θ N := by
  let c:ℝ≥0∞:=(ENNReal.ofReal (Fcrit θ))⁻¹*ENNReal.ofReal xiCrit^N
  have hF:(ENNReal.ofReal (Fcrit θ))≠0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩)).ne'
  have hx:ENNReal.ofReal xiCrit≠0:=(ENNReal.ofReal_pos.mpr criticalXi_native_pos).ne'
  have hc0:c≠0:=mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (pow_ne_zero N hx)
  have hct:c≠∞:=ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hF) (by simp)
  have hp:=actual_coefficient_finite_positive θ hθ N hN
  have he:(c*treeCoefficient N θ)⁻¹*c=(treeCoefficient N θ)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inr hp.2.ne) (Or.inr hp.1.ne')]
    calc
      c⁻¹*(treeCoefficient N θ)⁻¹*c=(c⁻¹*c)*(treeCoefficient N θ)⁻¹:=by ac_rfl
      _=(treeCoefficient N θ)⁻¹:=by rw [ENNReal.inv_mul_cancel hc0 hct,one_mul]
  rw [ProbabilityTheory.cond,criticalTreeMeasure_nonrootSize,actual_critical_size_restriction,
    smul_smul]
  change ((c*treeCoefficient N θ)⁻¹*c) • _=fixedSizeTreeMeasure θ N
  rw [he]
  rfl

lemma actual_critical_size_probability_positive_finite (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) :
    0<criticalTreeMeasure θ {t:FiniteTree | t.1.numLeaves=N} ∧
      criticalTreeMeasure θ {t:FiniteTree | t.1.numLeaves=N}<∞ := by
  rw [criticalTreeMeasure_nonrootSize]
  have hF:(ENNReal.ofReal (Fcrit θ))≠0 :=
    (ENNReal.ofReal_pos.mpr (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩)).ne'
  have hp:=actual_coefficient_finite_positive θ hθ N hN
  constructor
  · exact pos_iff_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (pow_ne_zero N (ENNReal.ofReal_pos.mpr criticalXi_native_pos).ne')) hp.1.ne')
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hF)) (by simp)) hp.2

lemma actual_totalSize_conditioning (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (n:ℕ) (hn:2 ≤ n) :
    (criticalTreeMeasure θ)[|{t:FiniteTree | t.1.numLeaves+1=n}]=fixedSizeTreeMeasure θ (n-1) := by
  have he:{t:FiniteTree | t.1.numLeaves+1=n}={t:FiniteTree | t.1.numLeaves=n-1} := by
    ext t
    simp only [mem_ofPred_eq]
    omega
  rw [he]
  exact actual_fixedSize_is_critical_conditioning θ hθ (n-1) (by omega)

end WP.V5.Brownian.BC.CriticalNormalization
