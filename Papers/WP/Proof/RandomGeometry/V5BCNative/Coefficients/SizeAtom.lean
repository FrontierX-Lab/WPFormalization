import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCFinitePrefixProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteObjects

/-! Literal total-size atoms of the actual weighted-cell measure. Neither
normalization nor a model probability mass function is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open scoped ENNReal

lemma measurableSet_nonrootSize (N:ℕ) :
    MeasurableSet {t:FiniteTree | t.1.numLeaves=N} := by
  have hm : Measurable (fun t:FiniteTree => t.1.numLeaves) :=
    WP.V5.BC.measurable_sigma_sections _ (fun s => by
      change Measurable (fun _:Coordinates s => s.numLeaves)
      exact measurable_const)
  exact hm (measurableSet_singleton _)

lemma measurableSet_totalSize (m:ℕ) :
    MeasurableSet {t:FiniteTree | t.1.numLeaves+1=m} := by
  have hm : Measurable (fun t:FiniteTree => t.1.numLeaves+1) :=
    WP.V5.BC.measurable_sigma_sections _ (fun s => by
      change Measurable (fun _:Coordinates s => s.numLeaves+1)
      exact measurable_const)
  exact hm (measurableSet_singleton _)

lemma criticalTreeMeasure_nonrootSize (θ:ℝ) (N:ℕ) :
    criticalTreeMeasure θ {t:FiniteTree | t.1.numLeaves=N} =
      (ENNReal.ofReal (Fcrit θ))⁻¹ * ENNReal.ofReal xiCrit^N * treeCoefficient N θ := by
  classical
  let A:Set FiniteTree := {t | t.1.numLeaves=N}
  have hA : MeasurableSet A := measurableSet_nonrootSize N
  rw [criticalTreeMeasure,Measure.smul_apply,Measure.sum_apply _ hA]
  simp only [smul_eq_mul]
  rw [mul_assoc]
  congr 1
  rw [treeCoefficient,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA]
  simp only [smul_eq_mul]
  by_cases hs:s.numLeaves=N
  · have hpre : Sigma.mk s ⁻¹' A=univ := by ext x; simp only [mem_preimage,A,mem_ofPred_eq,hs,mem_univ]
    simp only [hpre,hs,↓reduceIte]
  · have hpre : Sigma.mk s ⁻¹' A=∅ := by ext x; simp only [mem_preimage,A,mem_ofPred_eq,hs,mem_empty_iff_false]
    simp only [hpre,hs,↓reduceIte,measure_empty,mul_zero]

lemma criticalTreeMeasure_real_nonrootSize (θ:ℝ) (N:ℕ) :
    (criticalTreeMeasure θ).real {t:FiniteTree | t.1.numLeaves=N} =
      xiCrit^N*(treeCoefficient N θ).toReal/(Fcrit θ) := by
  rw [Measure.real,criticalTreeMeasure_nonrootSize]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal criticalXi_native_pos.le]
  by_cases hF:0≤Fcrit θ
  · rw [ENNReal.toReal_ofReal hF]
    ring
  · have hbad : cellMeasure θ = fun _ => 0 := by
      funext s
      have hθ : ¬ (0≤θ ∧ θ<Real.pi) := by
        intro ht
        exact hF (criticalF_native_pos θ ⟨ht.1,ht.2.le⟩).le
      unfold cellMeasure
      have hempty : {x:Coordinates s | Admissible θ s x}=∅ := by
        ext x
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro hx
        cases s with
        | nil => exact hθ hx
        | node u l r => cases u; exact hθ ⟨hx.1,hx.2.1⟩
      rw [hempty,Measure.restrict_empty]
    have hcoef : treeCoefficient N θ=0 := by simp [treeCoefficient,hbad]
    simp only [hcoef,ENNReal.toReal_zero,mul_zero,div_eq_mul_inv,zero_mul]

lemma criticalTreeMeasure_totalSize_zero :
    ∀ θ:ℝ, criticalTreeMeasure θ {t:FiniteTree | t.1.numLeaves+1=1}=0 := by
  intro θ
  have he : {t:FiniteTree | t.1.numLeaves+1=1}=∅ := by
    ext t
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    have ht:=BinaryTree.numLeaves_eq_numNodes_succ t.1
    omega
  rw [he,measure_empty]

lemma criticalTreeMeasure_real_totalSize (θ:ℝ) (m:ℕ) (hm : 2 ≤ m) :
    (criticalTreeMeasure θ).real {t:FiniteTree | t.1.numLeaves+1=m} =
      xiCrit^(m-1)*(treeCoefficient (m-1) θ).toReal/(Fcrit θ) := by
  have he : {t:FiniteTree | t.1.numLeaves+1=m}={t | t.1.numLeaves=m-1} := by
    ext t
    simp only [mem_ofPred_eq]
    omega
  rw [he,criticalTreeMeasure_real_nonrootSize]

end WP.V5.Brownian.BC.CoefficientRoot
