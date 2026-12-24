import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.Objects

/-! Genuine probability and joint Giry measurability of the actual shape
indexed red-vertex/corner/triangle-area mark kernel. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteUniformRootMark
open Common VertexRoot MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

theorem indexDegree_pos {s : Shape} (i : Index s) : 0 < indexDegree i := by
  cases i <;> norm_num [indexDegree]

theorem uniformIndex_probability (s : Shape) : IsProbabilityMeasure (uniformIndex s) := by
  constructor
  rw [uniformIndex,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_natCard,ENat.toENNReal_coe,smul_eq_mul,index_card]
  have hp : 0<2*s.numLeaves := by have := s.numLeaves_pos;omega
  have hp' : ((2*s.numLeaves : ℕ) : ℝ≥0∞)≠0 := by exact_mod_cast hp.ne'
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    ENNReal.inv_mul_cancel hp' (ENNReal.natCast_ne_top (2*s.numLeaves))

theorem uniformIndexCorner_probability {s : Shape} (i : Index s) :
    IsProbabilityMeasure (uniformIndexCorner i) := by
  constructor
  rw [uniformIndexCorner,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (indexDegree_pos i).ne') (by finiteness)

theorem attachCornerPoint_probability {s : Shape} (i : Index s) :
    IsProbabilityMeasure (attachCornerPoint i) := by
  let := uniformIndexCorner_probability i
  let := triangleProbability_probability
  unfold attachCornerPoint
  exact (Measure.isProbabilityMeasure_map_iff
    (WP.V5.BC.measurable_sigma_inclusion i).aemeasurable).mpr inferInstance

theorem markMeasure_probability (s : Shape) : IsProbabilityMeasure (markMeasure s) := by
  let := uniformIndex_probability s
  constructor
  rw [markMeasure,Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have he : (fun i : Index s => attachCornerPoint i univ)=fun _ => (1 : ℝ≥0∞) := by
    funext i
    let := attachCornerPoint_probability i
    exact measure_univ
  rw [he,lintegral_one,measure_univ]

theorem measurable_attachMark : Measurable attachMark := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  let := markMeasure_probability s
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmk : Measurable (fun q : Coordinates s × Mark s => (⟨s,q⟩ : MarkedCode)) :=
    WP.V5.BC.measurable_sigma_inclusion s
  have hm := measurable_measure_prodMk_left (ν := markMeasure s) (hA.preimage hmk)
  convert hm using 1
  funext x
  change ((markMeasure s).map (fun m => (⟨s,(x,m)⟩ : MarkedCode))) A=_
  have hf : Measurable (fun m : Mark s => (⟨s,(x,m)⟩ : MarkedCode)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hf hA]
  rfl

theorem attachMark_probability (t : FiniteTree) : IsProbabilityMeasure (attachMark t) := by
  let := markMeasure_probability t.1
  unfold attachMark
  have hm : Measurable (fun m => (⟨t.1,(t.2,m)⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem measurable_forgetMark : Measurable forgetMark := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion s).comp measurable_fst

theorem attachMark_forget (t : FiniteTree) : (attachMark t).map forgetMark=Measure.dirac t := by
  let := markMeasure_probability t.1
  have hm : Measurable (fun m => (⟨t.1,(t.2,m)⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  rw [attachMark,Measure.map_map measurable_forgetMark hm]
  change (markMeasure t.1).map (fun _ => t)=_
  simp

end WP.V5.Brownian.BC.FiniteUniformRootMark
