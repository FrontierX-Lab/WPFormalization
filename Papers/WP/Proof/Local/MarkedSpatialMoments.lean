import Papers.WP.Proof.Local.MarkedSpatialCharacteristic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCSpatialCharacteristicProducts

/-! Fifth moments and centering for a word that fixes the red bit at
every vertex. Recover the unnormalized degree event before restricting
to the read mark, whose conditional law may be singular across marks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

private theorem mark_le_degree (m : ℕ × ℕ) :
    ordinaryRootOffspringMarkSet m ⊆ ordinaryRootOffspringCountSet m.1 := by
  intro r hr
  exact congrArg Prod.fst (show ordinaryRootDegreeMark r.1 = m from hr)

theorem markedSlot_fifth (m : ℕ × ℕ) (hm : ordinaryMarkedOffspringWeight m ≠ 0)
    (j : Fin m.1) :
    MemLp (fun x : Fin m.1 → ℝ => x j) 5 (actualMarkedOrdinaryDisplacementLaw m) := by
  let μ := (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout
  let A := ordinaryRootOffspringMarkSet m
  let B := ordinaryRootOffspringCountSet m.1
  let f := ordinaryRootDisplacementVector m.1
  have hf : Measurable f := measurable_ordinaryRootDisplacementVector _
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let : IsFiniteMeasure μ := inferInstance
  have hA : μ A ≠ 0 := (ordinaryRootOffspringMarkSet_mass m).trans_ne hm
  have hB : μ B ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hA).trans_le
    (measure_mono (mark_le_degree m)))
  have hD := actualOrdinaryRootDisplacement_memLp_five m.1 j
  change MemLp _ 5 (((μ B)⁻¹ • μ.restrict B).map f) at hD
  rw [Measure.map_smul _ hf.aemeasurable] at hD
  have hD' := hD.smul_measure (measure_ne_top μ B)
  rw [smul_smul,ENNReal.mul_inv_cancel hB (measure_ne_top _ _),one_smul] at hD'
  change MemLp _ 5 (((μ A)⁻¹ • μ.restrict A).map f)
  rw [Measure.map_smul _ hf.aemeasurable]
  exact (hD'.mono_measure (Measure.map_mono
    (Measure.restrict_mono (mark_le_degree m) le_rfl) hf)).smul_measure
      (ENNReal.inv_ne_top.mpr hA)

variable {J : Type} [Fintype J]

def markedEdgeLaw (b : J → ℝ) (p : J → List ℕ) (a : List ℕ) (m : ℕ × ℕ) : Measure ℝ :=
  (actualMarkedOrdinaryDisplacementLaw m).map (pathFirstEdges b (markedPathTail p a))

theorem markedEdge_probability (b : J → ℝ) (p : J → List ℕ) (a : List ℕ)
    (m : ℕ × ℕ) (hm : ordinaryMarkedOffspringWeight m ≠ 0) :
    IsProbabilityMeasure (markedEdgeLaw b p a m) := by
  let := actualMarkedOrdinaryDisplacementLaw_isProbability m hm
  exact Measure.isProbabilityMeasure_map_iff
    (measurable_pathFirstEdges b (markedPathTail p a) m.1).aemeasurable |>.mpr this

theorem markedEdge_third (b : J → ℝ) (p : J → List ℕ) (a : List ℕ)
    (m : ℕ × ℕ) (hm : ordinaryMarkedOffspringWeight m ≠ 0) :
    MemLp id 3 (markedEdgeLaw b p a m) := by
  let := actualMarkedOrdinaryDisplacementLaw_isProbability m hm
  apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_pathFirstEdges b (markedPathTail p a) m.1).aemeasurable).mpr
  exact (pathFirstEdges_memLp_five b _ _ _ (markedSlot_fifth m hm)).mono_exponent (by norm_num)

theorem markedEdge_center (b : J → ℝ) (p : J → List ℕ) (a : List ℕ)
    (m : ℕ × ℕ) (hm : ordinaryMarkedOffspringWeight m ≠ 0) :
    (∫ x, x ∂markedEdgeLaw b p a m) = 0 := by
  let := actualMarkedOrdinaryDisplacementLaw_isProbability m hm
  rw [markedEdgeLaw,integral_map (f := fun x : ℝ => x)
    (measurable_pathFirstEdges b (markedPathTail p a) m.1).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact pathFirstEdges_integral_zero b _ _ _ (fun j =>
    (markedSlot_fifth m hm j).integrable (by norm_num))
    (actualMarkedOrdinaryDisplacementLaw_slot_mean_zero m)

theorem markedEdge_characteristic (b : J → ℝ) (p : J → List ℕ) (a : List ℕ)
    (m : ℕ × ℕ) :
    charFun (markedEdgeLaw b p a m) 1 =
      ∫ v, markedPathTest b p a m v ∂actualMarkedOrdinaryDisplacementLaw m := by
  rw [charFun_apply_real,markedEdgeLaw,integral_map
    (measurable_pathFirstEdges b _ m.1).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [markedPathTest,pathCharacteristicTest,Complex.ofReal_one,one_mul]
  rw [mul_comm]

end WP.V5.Brownian.BC.OrdinaryOffspring
