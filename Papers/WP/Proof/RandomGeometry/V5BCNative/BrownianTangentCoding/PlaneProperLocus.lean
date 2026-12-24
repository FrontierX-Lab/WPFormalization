import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneWindowReadout

/-! Borel support of the genuine proper plane codes. This permits a measure
concentrated on these paths to be read on the actual proper subtype. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter MeasureTheory

namespace WP.V5.Brownian.TangentCoding

abbrev NonnegativePlanePaths := NonnegativeLifetimePath × C(ℝ,ℝ)

private def planeDistanceAtRoot (u : NonnegativePlanePaths) (t : ℝ) : ℝ :=
  dist (planeCodeProjection u.1.val u.2 t) (planeCodeProjection u.1.val u.2 0)

/-- Properness in the literal time-code sense used by `ProperPlanePaths`. -/
def properPlaneCode (u : NonnegativePlanePaths) : Prop :=
  ∀ r : ℝ, Bornology.IsBounded (planeCodeProjection u.1.val u.2 ⁻¹'
    closedBall (planeCodeProjection u.1.val u.2 0) r)

private theorem measurable_planeDistanceAtRoot (t : ℝ) :
    Measurable (fun u => planeDistanceAtRoot u t) := by
  let f (u : NonnegativePlanePaths) : MarkedPlanePaths := (u,t,0)
  have hf : Measurable f := measurable_id.prodMk (measurable_const.prodMk measurable_const)
  let g (v : MarkedPlanePaths) : ℝ :=
    (chainEDistance (planeTreeSame v.1.1.val) (planeCost v.1.2) v.2.1 v.2.2).toReal
  have hg : Measurable g := ENNReal.measurable_toReal.comp measurable_marked_plane_chainEDistance
  change Measurable (g ∘ f)
  exact hg.comp hf

/-- Boundedness of every metric ball's preimage is detected by countably
many comparisons of distances at rational times. -/
theorem properPlaneCode_iff_rational (u : NonnegativePlanePaths) :
    properPlaneCode u ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ q : ℚ,
      (k : ℝ) < |(q : ℝ)| → (n : ℝ) ≤ planeDistanceAtRoot u q := by
  constructor
  · intro h n
    obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp (h (n : ℝ))
    obtain ⟨k,hK⟩ := exists_nat_gt R
    refine ⟨k,?_⟩
    intro q hq
    by_contra! hn
    have hv : (q : ℝ) ∈ planeCodeProjection u.1.val u.2 ⁻¹'
        closedBall (planeCodeProjection u.1.val u.2 0) (n : ℝ) := hn.le
    have hV := hR hv
    change dist (q : ℝ) 0 ≤ R at hV
    rw [Real.dist_eq,sub_zero] at hV
    exact (not_lt_of_ge hV) (hK.trans hq)
  · intro h r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    obtain ⟨k,hk⟩ := h n
    apply (isBounded_iff_subset_closedBall (0 : ℝ)).mpr
    refine ⟨(k:ℝ),?_⟩
    intro t ht
    change planeDistanceAtRoot u t ≤ r at ht
    change dist t 0 ≤ (k : ℝ)
    rw [Real.dist_eq,sub_zero]
    by_contra! hOut
    have hCont : Continuous (planeDistanceAtRoot u) :=
      (continuous_planeCodeProjection u.1.val u.2 u.2.continuous).dist continuous_const
    let S := {s : ℝ | (k : ℝ) < |s| ∧ planeDistanceAtRoot u s < (n : ℝ)}
    have hS : IsOpen S := (isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt hCont continuous_const)
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).exists_mem_open hS
      ⟨t,hOut,ht.trans_lt hn⟩
    exact (not_lt_of_ge (hk q hq.1)) hq.2

/-- The actual proper support is a Borel subset of the nonnegative path
space. No topological support condition on the label law is used. -/
theorem measurableSet_properPlaneCode : MeasurableSet {u : NonnegativePlanePaths | properPlaneCode u} := by
  simp_rw [properPlaneCode_iff_rational,Set.ofPred_forall,Set.ofPred_exists]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro k
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  by_cases hq : (k : ℝ) < |(q : ℝ)|
  · simp only [hq, true_implies]
    exact measurableSet_le measurable_const (measurable_planeDistanceAtRoot q)
  · simp [hq]

/-- Realize any sample of genuine nonnegative codes that is almost surely
proper on its exact proper subtype, preserving the original paths almost
surely. -/
theorem proper_plane_readout_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (u : Ω → NonnegativePlanePaths) (hU : Measurable u)
    (hGood : ∀ᵐ ω ∂ P, properPlaneCode (u ω)) :
    ∃ read : Ω → NonnegativeProperPlanePaths, Measurable read ∧
      ∀ᵐ ω ∂ P, (read ω).val.val = ((u ω).1.val,(u ω).2) := by
  classical
  obtain ⟨ω₀,h₀⟩ := hGood.exists
  let G : Set Ω := {ω | properPlaneCode (u ω)}
  have hG : MeasurableSet G := hU measurableSet_properPlaneCode
  let good (ω : G) : NonnegativeProperPlanePaths :=
    ⟨⟨((u ω).1.val,(u ω).2),ω.property⟩,(u ω).1.property⟩
  have hValue : Measurable (fun ω : G => ((u ω).1.val,(u ω).2)) :=
    ((measurable_subtype_coe.comp hU.fst).prodMk hU.snd).comp measurable_subtype_coe
  have hRead : Measurable good := hValue.subtype_mk.subtype_mk
  let read (ω : Ω) := if h : ω ∈ G then good ⟨ω,h⟩ else good ⟨ω₀,h₀⟩
  have hM : Measurable read := hRead.dite (g := fun _ : ↥(Gᶜ) => good ⟨ω₀,h₀⟩) measurable_const hG
  refine ⟨read,hM,?_⟩
  filter_upwards [hGood] with ω hω
  change ω ∈ G at hω
  simp [read,hω,good]

end WP.V5.Brownian.TangentCoding
