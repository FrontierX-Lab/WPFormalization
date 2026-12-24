import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideWeightedMeasure

/-! Organize the original first marginal as a sum over the actual
discrete angular chart indices and the selected physical patch vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common Common.Followup VertexRoot CyclicReroot FiniteUniformRootMark MeasureTheory Set
open FiniteForestCoding FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

abbrev AnySideChartIndex (N : ℕ) :=
  Σ _k : Fin (N+1), Σ p : PatchShape, Σ _a : BlackPort p → Shape, InteriorIndex p

def anySideChartTargetShape {N : ℕ} (u : AnySideChartIndex N) : Shape :=
  afterLeafSuccessors (forestFixedShape u.2.1 u.2.2.1) u.1.val

def anySideChartTargetIndex {N : ℕ} (u : AnySideChartIndex N) : Index (anySideChartTargetShape u) :=
  forestChartIndex u.2.1 u.2.2.1 u.1.val u.2.2.2

def anySideChartImage {N : ℕ} (u : AnySideChartIndex N) :
    Set (Coordinates (anySideChartTargetShape u)) :=
  (forestFixedAngularReroot u.2.1 u.2.2.1 u.1.val) '' forestFixedAngleDomain u.2.1 u.2.2.1

def anySideChartWeight {N : ℕ} (u : AnySideChartIndex N) : ℝ≥0∞ :=
  (VertexRoot.totalDegree u.2.1 : ℝ≥0∞)⁻¹

def anySideChartLeafCount {N : ℕ} (u : AnySideChartIndex N) : ℕ :=
  forestShapeLeafCount u.2.1 u.2.2.1

def anySideChartContribution {N : ℕ} (u : AnySideChartIndex N) : Measure MarkedCode :=
  if anySideChartLeafCount u = N+1 then anySideChartWeight u •
    (((WP.V5.BC.angleVolume (anySideChartTargetShape u)).restrict (anySideChartImage u)).prod
      (attachCornerPoint (anySideChartTargetIndex u))).map (Sigma.mk (anySideChartTargetShape u))
  else 0

private theorem loosedChart_contribution (N : ℕ) (k : Fin (N+1))
    (p : PatchShape) (a : BlackPort p → Shape)
    (hN : forestShapeLeafCount p a = N+1) :
    forestShapeRawWeight p a • (forestShapeAngleMeasure p a).map (forestChartReadout p a k.val) =
      ENNReal.ofReal (xiCrit ^ (N+1) / ordinaryQ ^ 2) •
        Measure.sum (fun i : InteriorIndex p => anySideChartContribution (⟨k,p,a,i⟩ : AnySideChartIndex N)) := by
  classical
  by_cases hp : 0 < associatedCount p
  · let s := afterLeafSuccessors (forestFixedShape p a) k.val
    let μ := (WP.V5.BC.angleVolume s).restrict
      ((forestFixedAngularReroot p a k.val) '' forestFixedAngleDomain p a)
    let ν := (patchRootMarkMeasure p).map (forestChartMark p a k.val)
    let attach (i : InteriorIndex p) := attachCornerPoint (forestChartIndex p a k.val i)
    let g (x : Coordinates s × Mark s) : MarkedCode := ⟨s,x⟩
    let w := ENNReal.ofReal (rootBias p)
    let c := ENNReal.ofReal (xiCrit ^ (N+1) / ordinaryQ ^ 2)
    let t : ℝ≥0∞ := (VertexRoot.totalDegree p : ℝ≥0∞)⁻¹
    have hg : Measurable g := WP.V5.BC.measurable_sigma_inclusion s
    let (i : InteriorIndex p) := attachCornerPoint_probability (forestChartIndex p a k.val i)
    have hBias : w • ν = t • Measure.sum attach := forestChartMark_areaBias p a k.val hp
    rw [forestChartReadout_map_product,forestShapeRawWeight,hN]
    change (c*w) • (μ.prod ν).map g =
      c • Measure.sum (fun i : InteriorIndex p => anySideChartContribution (⟨k,p,a,i⟩ : AnySideChartIndex N))
    have hDist : (μ.prod (w • ν)).map g =
        Measure.sum (fun i : InteriorIndex p => anySideChartContribution (⟨k,p,a,i⟩ : AnySideChartIndex N)) := by
      rw [hBias,Measure.prod_smul_right,Measure.map_smul _ hg.aemeasurable,
        Measure.prod_sum_right,Measure.map_sum hg.aemeasurable]
      ext X hX
      simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hX]
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext i
      change t * (μ.prod (attach i)).map g X =
        anySideChartContribution (⟨k,p,a,i⟩ : AnySideChartIndex N) X
      simp only [anySideChartContribution,anySideChartLeafCount,hN,ite_eq_left rfl,
        Measure.smul_apply,smul_eq_mul]
      rfl
    rw [← hDist,Measure.prod_smul_right,Measure.map_smul _ hg.aemeasurable,smul_smul]
  · have hn : associatedCount p = 0 := Nat.eq_zero_of_not_pos hp
    have he : IsEmpty (InteriorIndex p) := by
      by_contra h
      have hI : Nonempty (InteriorIndex p) := not_isEmpty_iff.mp h
      let := hI
      exact hp (by rw [associatedCount]; exact Nat.card_pos)
    let := he
    have hRaw : forestShapeRawWeight p a = 0 := by
      simp [forestShapeRawWeight,rootBias,hn,ENNReal.ofReal_zero]
    rw [hRaw,zero_smul]
    ext X hX
    simp

/-- The original all-leaf first marginal has one positive scalar shared
by all its original discrete chart indices. -/
theorem finiteAnySideCandidateJoint_first_chart_sum (N : ℕ) (hN : 0 < N) :
    ∃ c : ℝ≥0∞, (finiteAnySideCandidateJoint N).map Prod.fst =
      c • Measure.sum (fun u : AnySideChartIndex N => anySideChartContribution u) := by
  let c := ENNReal.ofReal (xiCrit ^ (N+1) / ordinaryQ ^ 2)
  let z := (rootNormalizer (N+1))⁻¹ * (biasedRootPatchMeasure univ)⁻¹
  refine ⟨(N+1 : ℝ≥0∞)⁻¹ * z * c,?_⟩
  rw [finiteAnySideCandidateJoint_first_shape_sum N hN]
  ext X hX
  simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hX]
  let F (u : AnySideChartIndex N) := anySideChartContribution u X
  have hSum : ∑' u : AnySideChartIndex N, F u =
      ∑' k : Fin (N+1), ∑' p : PatchShape, ∑' a : BlackPort p → Shape,
        ∑' i : InteriorIndex p, F ⟨k,p,a,i⟩ := by
    change (∑' u : Σ _k : Fin (N+1), Σ p : PatchShape, Σ _a : BlackPort p → Shape,
      InteriorIndex p, F u) = _
    rw [ENNReal.tsum_sigma']
    congr 1
    funext k
    rw [ENNReal.tsum_sigma']
    congr 1
    funext p
    rw [ENNReal.tsum_sigma']
  have hInner (k : Fin (N+1)) (p : PatchShape) (a : BlackPort p → Shape) :
      (if forestShapeLeafCount p a = N+1 then
        forestShapeRawWeight p a • (forestShapeAngleMeasure p a).map
          (forestChartReadout p a k.val) else 0) X =
      c * ∑' i : InteriorIndex p, F ⟨k,p,a,i⟩ := by
    by_cases hZ : forestShapeLeafCount p a = N+1
    · rw [ite_eq_left hZ,loosedChart_contribution N k p a hZ]
      simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hX]
      rfl
    · simp [F,anySideChartContribution,anySideChartLeafCount,hZ]
  change _ = _ * (∑' u : AnySideChartIndex N, F u)
  rw [hSum]
  simp only [hInner,ENNReal.tsum_mul_left,z,mul_assoc]

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
