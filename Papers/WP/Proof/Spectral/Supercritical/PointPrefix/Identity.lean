import Papers.WP.Proof.Spectral.V5LowEnergyCarrier

/-! Pure measure algebra for the SAME real point spectrum and original
low-energy carrier. Multiplicity, zero/quarter conventions and possible
infinite mass are preserved; no PDE, discreteness or finite-area theorem. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.PointPrefix
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

/-- On (0,t], t<quarter, the literal positive subquarter restriction equals
full point spectrum with its original extended multiplicities. -/
theorem positive_subquarter_Ioc_eq_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H→ₗ.[ℂ]H) (t : ℝ) (ht : t<1/4) :
    positiveSubquarterMeasure A (Ioc 0 t)=pointSpectralMeasure A (Ioc 0 t) := by
  classical
  rw [positiveSubquarterMeasure,pointSpectralMeasure,
    Measure.sum_apply _ measurableSet_Ioc,Measure.sum_apply _ measurableSet_Ioc]
  apply tsum_congr
  intro x
  by_cases h:x∈Ioc (0:ℝ) t
  · have hx : 0<x ∧x<1/4:=⟨h.1,h.2.trans_lt ht⟩
    rw [ite_eq_left hx]
  · split_ifs <;> simp [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioc,h]

/-- EXACT same actual Laplacian: original lowEnergyMeasure prefix equals
its full real pointSpectralMeasure(Ioc0t). Zero is deleted by the literal
weight/Ioc convention, not by a full-kernel assumption. -/
theorem actual_lowEnergy_prefix_eq_point
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (t : ℝ) (ht : t<1/4) :
    ActualOperator.lowEnergyMeasure Gamma hG {e|e.val≤t}=
      pointSpectralMeasure (ActualOperator.laplacian Gamma hG) (Ioc 0 t) := by
  classical
  have hB : MeasurableSet {e : ActualOperator.LowEnergy|e.val≤t}:=
    measurableSet_le measurable_subtype_coe measurable_const
  rw [ActualOperator.lowEnergyMeasure,Measure.sum_apply _ hB,
    pointSpectralMeasure,Measure.sum_apply _ measurableSet_Ioc]
  calc
    _=∑'e : ActualOperator.LowEnergy,(Ioc (0:ℝ) t).indicator
        (fun x=>multiplicity (ActualOperator.laplacian Gamma hG) x) e.val := by
      apply tsum_congr
      intro e
      by_cases h0:0<e.val <;> by_cases he:e.val≤t <;>
        simp [h0,he,Measure.smul_apply,Measure.dirac_apply' _ hB,Set.indicator]
    _=∑'x : ℝ,(Ico (0:ℝ) (1/4)).indicator ((Ioc (0:ℝ) t).indicator
        (fun x=>multiplicity (ActualOperator.laplacian Gamma hG) x)) x :=
      tsum_subtype (Ico (0:ℝ) (1/4)) ((Ioc (0:ℝ) t).indicator
        (fun x=>multiplicity (ActualOperator.laplacian Gamma hG) x))
    _=∑'x : ℝ,(Ioc (0:ℝ) t).indicator (fun x=>multiplicity (ActualOperator.laplacian Gamma hG) x) x := by
      apply tsum_congr
      intro x
      by_cases hx:x∈Ioc (0:ℝ) t
      · have hsmall:x∈Ico (0:ℝ) (1/4):=⟨hx.1.le,hx.2.trans_lt ht⟩
        simp only [Set.indicator_of_mem hsmall]
      · simp only [Set.indicator_apply,hx,ite_false,ite_self]
    _=_ := by
      apply tsum_congr
      intro x
      rw [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioc]
      simp only [smul_eq_mul,Set.indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]

end WP.V5.Stage1.PointPrefix
