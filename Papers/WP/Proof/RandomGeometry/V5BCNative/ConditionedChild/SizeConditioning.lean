import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.ChildPositivity

/-! Conditioning the FIXED actual ordinary pi/2 child at its exact nonroot
leaf size gives the SAME actual canonical finite-size BC tree law. This is
a literal angular-cell measure identity, not a model choice or Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ChildLaw
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

def sizeCells (m : ℕ) : Measure FiniteTree :=
  Measure.sum (fun s : Shape => if s.numLeaves = m then
    (cellMeasure (Real.pi/2) s).map (Sigma.mk s) else 0)

def sizeScale (m : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Fcrit (Real.pi/2)))⁻¹ * ENNReal.ofReal xiCrit ^ m

def conditionedChild (m : ℕ) : Measure FiniteTree :=
  (ordinaryLeafMass m)⁻¹ • ordinaryChildLaw.restrict {t | t.1.numLeaves = m}

theorem measurableSet_childSize (m : ℕ) : MeasurableSet {t : FiniteTree | t.1.numLeaves = m} :=
  measurable_nonrootLeaves (measurableSet_singleton m)

theorem sizeCells_mass (m : ℕ) : sizeCells m univ = treeCoefficient m (Real.pi/2) := by
  classical
  rw [sizeCells,Measure.sum_apply _ MeasurableSet.univ,treeCoefficient]
  apply tsum_congr
  intro s
  by_cases h : s.numLeaves = m
  · simp [h,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) MeasurableSet.univ]
  · simp [h]

theorem ordinary_restrict_size (m : ℕ) :
    ordinaryChildLaw.restrict {t | t.1.numLeaves = m} = sizeScale m • sizeCells m := by
  classical
  ext A hA
  have hm := measurableSet_childSize m
  have hc (s : Shape) : ((cellMeasure (Real.pi/2) s).map (Sigma.mk s))
      (A ∩ {t | t.1.numLeaves = m}) =
      if s.numLeaves = m then ((cellMeasure (Real.pi/2) s).map (Sigma.mk s)) A else 0 := by
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) (hA.inter hm)]
    by_cases h : s.numLeaves = m
    · rw [if_pos h,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA]
      congr 1
      ext x
      simp [h]
    · rw [if_neg h]
      have he : (Sigma.mk s) ⁻¹' (A ∩ {t : FiniteTree | t.1.numLeaves = m}) = ∅ := by
        ext x
        simp [h]
      rw [he,measure_empty]
  rw [Measure.restrict_apply hA,ordinaryChildLaw,criticalTreeMeasure,
    Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ (hA.inter hm),
    Measure.smul_apply,smul_eq_mul,sizeCells,Measure.sum_apply _ hA]
  simp_rw [Measure.smul_apply,smul_eq_mul,hc]
  have hw (s : Shape) : ENNReal.ofReal xiCrit ^ s.numLeaves *
      (if s.numLeaves = m then ((cellMeasure (Real.pi/2) s).map (Sigma.mk s)) A else 0) =
      ENNReal.ofReal xiCrit ^ m *
        (if s.numLeaves = m then ((cellMeasure (Real.pi/2) s).map (Sigma.mk s)) A else 0) := by
    by_cases h : s.numLeaves = m <;> simp [h]
  simp_rw [hw]
  rw [ENNReal.tsum_mul_left]
  unfold sizeScale
  rw [← mul_assoc]
  congr 1
  apply tsum_congr
  intro s
  by_cases h : s.numLeaves = m <;> simp [h]

theorem ordinaryLeafMass_eq_sizeScale (m : ℕ) :
    ordinaryLeafMass m = sizeScale m * treeCoefficient m (Real.pi/2) := by
  have h := congrArg (fun μ : Measure FiniteTree => μ univ) (ordinary_restrict_size m)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,sizeCells_mass] at h
  exact h

theorem sizeScale_ne_zero (m : ℕ) : sizeScale m ≠ 0 := by
  unfold sizeScale
  apply mul_ne_zero
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr
      (by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos)))

theorem sizeScale_ne_top (m : ℕ) : sizeScale m ≠ ∞ := by
  have hf : (ENNReal.ofReal (Fcrit (Real.pi/2)))⁻¹ ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (ENNReal.ofReal_pos.mpr NativeQ.ordinaryQ_pos)
  unfold sizeScale
  finiteness

theorem childCoefficient_ne_zero (m : ℕ) (hm : 0 < m) : treeCoefficient m (Real.pi/2) ≠ 0 := by
  rw [← legacy_treeCoefficient]
  exact ne_of_gt (WP.V5.BC.treeCoefficient_pos _ m (by constructor <;> linarith [Real.pi_pos]) hm)

theorem childCoefficient_ne_top (m : ℕ) : treeCoefficient m (Real.pi/2) ≠ ∞ := by
  rw [← legacy_treeCoefficient]
  exact ne_of_lt (WP.V5.BC.treeCoefficient_lt_top _ m)

theorem ordinaryLeafMass_ne_top (m : ℕ) : ordinaryLeafMass m ≠ ∞ := by
  rw [ordinaryLeafMass_eq_sizeScale]
  have hs := sizeScale_ne_top m
  have hc := childCoefficient_ne_top m
  finiteness

theorem conditionedChild_eq_fixedSize (m : ℕ) (hm : 0 < m) :
    conditionedChild m = fixedSizeTreeMeasure (Real.pi/2) m := by
  have hc : (sizeScale m * treeCoefficient m (Real.pi/2)) * (treeCoefficient m (Real.pi/2))⁻¹ =
      sizeScale m := by
    rw [mul_assoc,ENNReal.mul_inv_cancel (childCoefficient_ne_zero m hm) (childCoefficient_ne_top m),mul_one]
  have hh : (ordinaryLeafMass m)⁻¹ * sizeScale m = (treeCoefficient m (Real.pi/2))⁻¹ := by
    calc
      _ = (ordinaryLeafMass m)⁻¹ *
          ((sizeScale m * treeCoefficient m (Real.pi/2)) * (treeCoefficient m (Real.pi/2))⁻¹) := by rw [hc]
      _ = ((ordinaryLeafMass m)⁻¹ * ordinaryLeafMass m) * (treeCoefficient m (Real.pi/2))⁻¹ := by
        rw [ordinaryLeafMass_eq_sizeScale]
        ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel (ne_of_gt (NativeQ.ordinaryLeafMass_pos m hm))
          (ordinaryLeafMass_ne_top m),one_mul]
  rw [conditionedChild,ordinary_restrict_size,smul_smul,hh]
  rfl

theorem conditionedChild_probability (m : ℕ) (hm : 0 < m) : IsProbabilityMeasure (conditionedChild m) := by
  constructor
  rw [conditionedChild,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (NativeQ.ordinaryLeafMass_pos m hm)) (ordinaryLeafMass_ne_top m)

theorem fixedSizeTreeMeasure_half_probability (m : ℕ) (hm : 0 < m) :
    IsProbabilityMeasure (fixedSizeTreeMeasure (Real.pi/2) m) := by
  rw [← conditionedChild_eq_fixedSize m hm]
  exact conditionedChild_probability m hm

end WP.V5.Brownian.BC.ChildLaw
