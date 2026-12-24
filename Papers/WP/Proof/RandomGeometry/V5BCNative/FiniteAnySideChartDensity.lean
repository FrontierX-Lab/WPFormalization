import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartPoints

/-! Group the true chart measures at the same original rooted shape
and physical marked vertex before integrating their angular multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common Common.Followup VertexRoot CyclicReroot FiniteUniformRootMark MeasureTheory Set
open FiniteForestCoding FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

abbrev AnySideKeyFibre (N : ℕ) (v : AnySideChartKey) :=
  {u : AnySideChartIndex N // anySideChartKey u = v}

def anySideKeyImage {N : ℕ} {v : AnySideChartKey} (u : AnySideKeyFibre N v) :
    Set (Coordinates v.1) :=
  if anySideChartLeafCount u.val = N+1 then
    (fun x : Coordinates v.1 =>
      cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) u.property.symm) x) ⁻¹'
        anySideChartImage u.val
  else ∅

theorem measurableSet_anySideKeyImage {N : ℕ} {v : AnySideChartKey}
    (u : AnySideKeyFibre N v) : MeasurableSet (anySideKeyImage u) := by
  obtain ⟨u,h⟩ := u
  subst v
  unfold anySideKeyImage
  split_ifs
  · let a := u.2.2.1
    let p := u.2.1
    let E := forestFixedAngularReroot p a u.1.val
    change MeasurableSet (id ⁻¹' (E '' forestFixedAngleDomain p a))
    rw [preimage_id_eq]
    exact E.measurableSet_image.mpr (measurableSet_forestFixedAngleDomain p a)
  · exact MeasurableSet.empty

theorem anySideChartContribution_at_key {N : ℕ} {v : AnySideChartKey}
    (u : AnySideKeyFibre N v) :
    anySideChartContribution u.val = anySideChartWeight u.val •
      (((WP.V5.BC.angleVolume v.1).restrict (anySideKeyImage u)).prod
        (attachCornerPoint v.2)).map (Sigma.mk v.1) := by
  obtain ⟨u,h⟩ := u
  subst v
  unfold anySideKeyImage anySideChartContribution
  split_ifs
  · rfl
  · rw [Measure.restrict_empty,Measure.zero_prod,Measure.map_zero,smul_zero]

/-- If the genuine angular chart multiplicity is its strict-cell
indicator, summing the original chart measures gives the marked code law. -/
theorem finiteAnySideCandidateJoint_first_of_chart_density (N : ℕ) (hN : 0 < N)
    (hDensity : ∀ v : AnySideChartKey,
      (fun x : Coordinates v.1 => ∑' u : AnySideKeyFibre N v,
        (anySideKeyImage u).indicator (fun _ => anySideChartWeight u.val) x)
        =ᵐ[WP.V5.BC.angleVolume v.1]
          (if v.1.numLeaves = N then {x | StrictAdmissible 0 v.1 x} else ∅).indicator 1) :
    (finiteAnySideCandidateJoint N).map Prod.fst = markedCodeLaw 0 N := by
  let μ := (finiteAnySideCandidateJoint N).map Prod.fst
  let ν := markedCodeLaw 0 N
  let := finiteAnySideCandidateJoint_probability N hN
  let : IsProbabilityMeasure μ := by
    constructor
    change ((finiteAnySideCandidateJoint N).map Prod.fst) univ = 1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ]
  let : IsProbabilityMeasure ν := markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  obtain ⟨c,hc⟩ := finiteAnySideCandidateJoint_first_chart_sum N hN
  let m (v : AnySideChartKey) := Measure.sum fun u : AnySideKeyFibre N v =>
    anySideChartContribution u.val
  have hChart : μ = c • Measure.sum m := by
    refine hc.trans (congrArg (fun m : Measure MarkedCode => c • m) ?_)
    ext X hX
    simp only [m,Measure.sum_apply _ hX]
    exact (ENNReal.tsum_fiberwise (fun u : AnySideChartIndex N => anySideChartContribution u X)
      anySideChartKey).symm
  let contribution (v : AnySideChartKey) : Measure MarkedCode :=
    ((cellMeasure 0 v.1).prod (attachCornerPoint v.2)).map
      (fun data : Coordinates v.1 × Mark v.1 => (⟨v.1,data⟩ : MarkedCode))
  have hSum (v : AnySideChartKey) :
      m v = if v.1.numLeaves = N then contribution v else 0 := by
    let μ₀ := WP.V5.BC.angleVolume v.1
    let Y : Set (Coordinates v.1) :=
      if v.1.numLeaves = N then {x | StrictAdmissible 0 v.1 x} else ∅
    have hY : MeasurableSet Y := by
      unfold Y
      split_ifs
      · exact measurableSet_strictAdmissible _ _
      · exact MeasurableSet.empty
    have hMeasure := weighted_chart_volume_eq_of_density μ₀ Y hY
      (fun u : AnySideKeyFibre N v => anySideKeyImage u) (fun u => measurableSet_anySideKeyImage u)
      (fun u => anySideChartWeight u.val) (hDensity v)
    let g (p : Coordinates v.1 × Mark v.1) : MarkedCode := ⟨v.1,p⟩
    let ν₀ := attachCornerPoint v.2
    have hg : Measurable g := WP.V5.BC.measurable_sigma_inclusion v.1
    let := attachCornerPoint_probability v.2
    have hM : m v = ((μ₀.restrict Y).prod ν₀).map g := by
      unfold m
      rw [← hMeasure,Measure.prod_sum_left,Measure.map_sum hg.aemeasurable]
      congr 1
      funext u
      rw [anySideChartContribution_at_key u,Measure.prod_smul_left,
        Measure.map_smul _ hg.aemeasurable]
    rw [hM]
    by_cases hSize : v.1.numLeaves = N
    · rw [ite_eq_left hSize]
      change (((WP.V5.BC.angleVolume v.1).restrict Y).prod ν₀).map g = _
      simp only [Y,ite_eq_left hSize,Common.Followup.cellMeasure_eq_strict,contribution]
      rfl
    · rw [ite_eq_right hSize]
      change ((μ₀.restrict Y).prod ν₀).map g = _
      simp only [Y,ite_eq_right hSize,Measure.restrict_empty,Measure.zero_prod,Measure.map_zero]
  let A := Measure.sum (fun v : AnySideChartKey =>
    if v.1.numLeaves = N then contribution v else 0)
  have hμ : μ = c • A := by
    exact hChart.trans (congrArg (fun f : AnySideChartKey → Measure MarkedCode =>
      c • Measure.sum f) (funext hSum))
  have hShape : A = Measure.sum (fun s : Shape => if s.numLeaves = N then
      Measure.sum (fun i : Index s => contribution ⟨s,i⟩) else 0) := by
    ext X hX
    simp only [A,Measure.sum_apply _ hX]
    change (∑' v : Σ s : Shape, Index s,
      (if v.1.numLeaves = N then contribution v else 0) X) = _
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro s
    by_cases hs : s.numLeaves = N <;> simp [hs]
  let z : ℝ≥0∞ := (treeCoefficient N 0)⁻¹ * (2*N : ℝ≥0∞)⁻¹
  have hν : ν = z • A := by
    change markedCodeLaw 0 N = z • A
    rw [markedCodeLaw_zero_count_shape_sum N,hShape]
    ext X hX
    simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hX,z,mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    by_cases hs : s.numLeaves = N
    · simp only [ite_eq_left hs,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hX]
      rfl
    · rw [ite_eq_right hs,ite_eq_right hs]
      exact (mul_zero _).symm
  have hz0 : z ≠ 0 := by
    intro hz
    have hx := congrArg (fun μ : Measure MarkedCode => μ univ) hν
    rw [measure_univ,hz,zero_smul] at hx
    exact one_ne_zero hx
  have hA0 : A univ ≠ 0 := by
    intro h0
    have h := congrArg (fun μ : Measure MarkedCode => μ univ) hν
    rw [measure_univ,Measure.smul_apply,smul_eq_mul,h0,mul_zero] at h
    exact one_ne_zero h
  have hzt : z ≠ ∞ := by
    intro hz
    have hx := congrArg (fun μ : Measure MarkedCode => μ univ) hν
    rw [measure_univ,hz,Measure.smul_apply,smul_eq_mul,ENNReal.top_mul hA0] at hx
    exact ENNReal.one_ne_top hx
  have hScale : μ = (c*z⁻¹) • ν := by
    rw [hμ,hν,smul_smul,mul_assoc,ENNReal.inv_mul_cancel hz0 hzt,mul_one]
  exact probability_eq_of_smul μ ν (c*z⁻¹) hScale

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
