import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualAreaClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFixedLeafError

/-! The exact original (74) and (75) use one physical contour clock. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups unitInterval Topology ENNReal ProbabilityTheory

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WPQStarClassCoupling
open WP.V5.Brownian WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Task2.CriticalMoving.Joint

attribute [local irreducible] nearestLeafTime nearestLeafIndex actualFiniteContourLeaf finitePhysicalLeafAddressAt
  finiteOriginVerticalDepth finiteOriginUnitCuspDepth

private theorem original_leaf_representative_distance_of_rows_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2))
    (hZero : ∀ t, f t none = 0)
    (hRows : ∀ (t : StrictFiniteTree 0), 2 ≤ t.val.1.numLeaves →
      let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      ∃ _ : (i : Fin D) → FiniteOriginIndexedRedVisit t (F.realize t)
          (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)), x D = 1) :
    let Γ n := finiteCofiniteGroup F ∘ tree n
    let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times n (ω : Ω n) := actualOppositeContourLeafTimes (size n) (tree n ω)
    let time n (q : Ω n × ℍ) := originalLeafClockTime F f (tree n q.1,q.2)
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (time n)
    let μ n := P n ⊗ₘ ρ n
    ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => μ n {w | ε < ((size n:ℝ)+1)^(-(1/4):ℝ) *
      orbitDistance (Γ n w.1).val w.2.2
        (actualFiniteContourLeaf (size n) (tree n w.1) (unitInterval.symm w.2.1))}) atTop (𝓝 0) := by
  intro Γ hΓ times time ρ μ
  let V (n : ℕ) (w : Ω n × (I × ℍ)) := finiteOriginVerticalDepth F (tree n w.1) w.2.2
  let W (n : ℕ) (w : Ω n × (I × ℍ)) := finiteOriginUnitCuspDepth F (tree n w.1) w.2.2
  let D (n : ℕ) (w : Ω n × (I × ℍ)) := orbitDistance (Γ n w.1).val w.2.2
    (actualFiniteContourLeaf (size n) (tree n w.1) (unitInterval.symm w.2.1))
  let E (n : ℕ) := originalClippedWindowError (size n)
  let BadAngle (n : ℕ) : Set (Ω n × (I × ℍ)) :=
    {w | (tree n w.1).val ∈ originalContourSmallAngleEvent (originalContourAngleCutoff (size n))}
  let BadBranch (n : ℕ) : Set (Ω n × (I × ℍ)) :=
    {w | originalContourBranchCutoff (size n) ≤
      maxExtremeBranchLength (decode (tree n w.1).val.1 (tree n w.1).val.2)}
  let Good (n : ℕ) : Set (Ω n × (I × ℍ)) := {w | D n w ≤ 2*V n w+W n w+E n}
  have hTimes (n : ℕ) (j : Fin (size n+1)) : Measurable (fun ω => times n ω j) :=
    (measurable_actualOppositeContourLeafTimes (size n) j).comp (hTree n)
  have hTime (n : ℕ) : Measurable (time n) :=
    (measurable_originalLeafClockTime F f hf).comp (((hTree n).comp measurable_fst).prodMk measurable_snd)
  let _ : ∀ n, IsMarkovKernel (ρ n) :=
    fun n => fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (time n) (hTime n)
  have hMark (n : ℕ) :
      Measurable (fun w : Ω n × (I × ℍ) => actualFiniteContourLeaf (size n) (tree n w.1) (unitInterval.symm w.2.1)) :=
    (measurable_actualFiniteContourLeaf (size n)).comp (((hTree n).comp measurable_fst).prodMk
      (unitInterval.continuous_symm.measurable.comp measurable_snd.fst))
  have hD (n : ℕ) : Measurable (D n) :=
    measurable_orbitDistance_of_measurable (measurable_subtype_coe.comp ((hΓ n).comp measurable_fst))
      measurable_snd.snd (hMark n)
  let pair (n : ℕ) (w : Ω n × (I × ℍ)) : StrictFiniteTree 0 × ℍ := (tree n w.1,w.2.2)
  have hPair (n : ℕ) : Measurable (pair n) :=
    ((hTree n).comp measurable_fst).prodMk measurable_snd.snd
  have hV (n : ℕ) : Measurable (V n) := by
    change Measurable ((fun x : StrictFiniteTree 0 × ℍ => finiteOriginVerticalDepth F x.1 x.2) ∘ pair n)
    exact (measurable_finiteOriginVerticalDepth_joint F).comp (hPair n)
  have hW (n : ℕ) : Measurable (W n) := by
    change Measurable ((fun x : StrictFiniteTree 0 × ℍ => finiteOriginUnitCuspDepth F x.1 x.2) ∘ pair n)
    exact (measurable_finiteOriginUnitCuspDepth_joint F).comp (hPair n)
  have hA (n : ℕ) : MeasurableSet (BadAngle n) :=
    (measurableSet_originalContourSmallAngleEvent _).preimage
      (measurable_subtype_coe.comp ((hTree n).comp measurable_fst))
  have hB (n : ℕ) : MeasurableSet (BadBranch n) :=
    (measurableSet_le measurable_const measurable_finiteContour_maxExtremeBranchLength).preimage
      (measurable_subtype_coe.comp ((hTree n).comp measurable_fst))
  have hGood (n : ℕ) : MeasurableSet (Good n) := measurableSet_le (hD n)
    (((measurable_const.mul (hV n)).add (hW n)).add measurable_const)
  have hAE (n : ℕ) (hn : 2 ≤ size n) : ∀ᵐ w ∂μ n, w ∈ BadAngle n ∪ BadBranch n ∪ Good n := by
    apply Measure.ae_compProd_of_ae_ae (μ := P n) (κ := ρ n)
      (p := fun w => w ∈ BadAngle n ∪ BadBranch n ∪ Good n)
      (((hA n).union (hB n)).union (hGood n))
    have hn₀ := (show 0 < (2:ℕ) by decide).trans_le hn
    have hSizesOnLaw : ∀ᵐ t ∂(P n).map (tree n), t.val.1.numLeaves = size n := by
      rw [hTreeLaw n hn₀]
      exact strict_bc_tree_ae_actual_size (size n) hn₀
    have hSize : ∀ᵐ ω ∂P n, (tree n ω).val.1.numLeaves = size n :=
      ae_of_ae_map (hTree n).aemeasurable hSizesOnLaw
    filter_upwards [hSize] with ω hN
    let t := tree n ω
    by_cases hAngle : t.val ∈ originalContourSmallAngleEvent (originalContourAngleCutoff (size n))
    · exact Eventually.of_forall (fun _ => Or.inl (Or.inl hAngle))
    by_cases hBranch : originalContourBranchCutoff (size n) ≤ maxExtremeBranchLength (decode t.val.1 t.val.2)
    · exact Eventually.of_forall (fun _ => Or.inl (Or.inr hBranch))
    have htN : 2 ≤ t.val.1.numLeaves := hN.symm ▸ hn
    have hG := finiteOrigin_nearest_representative_ae_at_size F f t (size n) hN htN (hZero t) (hRows t htN)
      hAngle (lt_of_not_ge hBranch).le
    change ∀ᵐ w ∂fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (time n) ω,
      (ω,w) ∈ BadAngle n ∪ BadBranch n ∪ Good n
    rw [fullAreaLeafTimeKernel_apply (Γ n) (hΓ n) (times n) (hTimes n) (time n) (hTime n) ω]
    have hRnd : Measurable (fun z : ℍ => (nearestLeafTime (times n ω) (time n (ω,z)),z)) :=
      (measurable_nearestLeafTime (fun _ : ℍ => times n ω) (fun z => time n (ω,z))
        (fun _ => measurable_const)
        ((hTime n).comp (measurable_const.prodMk measurable_id))).prodMk measurable_id
    have hSection : Measurable (Prod.mk ω : I × ℍ → Ω n × (I × ℍ)) :=
      measurable_const.prodMk measurable_id
    apply (ae_map_iff (p := fun w => (ω,w) ∈ BadAngle n ∪ BadBranch n ∪ Good n) hRnd.aemeasurable
      (hSection (((hA n).union (hB n)).union (hGood n)))).mpr
    filter_upwards [hG] with z hz
    right
    change orbitDistance (finiteCofiniteGroup F t).val z
      (actualFiniteContourLeaf (size n) t (unitInterval.symm
        (nearestLeafTime (actualOppositeContourLeafTimes (size n) t) (originalLeafClockTime F f (t,z))))) ≤
      2*finiteOriginVerticalDepth F t z + finiteOriginUnitCuspDepth F t z + originalClippedWindowError (size n)
    exact hz
  have hAng := original_strictFiniteTree_small_angle_joint_mass_vanishes_along_sizes P size hSizes tree hTree hTreeLaw ρ
  have hRun := original_strictFiniteTree_max_extreme_branch_joint_mass_vanishes_along_sizes P size hSizes tree hTree hTreeLaw ρ
  have hMass : Tendsto (fun n => μ n (Good n)ᶜ) atTop (𝓝 0) := by
    have hU : Tendsto (fun n => μ n (BadAngle n) + μ n (BadBranch n)) atTop (𝓝 0) := by
      simpa only [add_zero] using hAng.add hRun
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall (fun _ => bot_le))
    filter_upwards [hSizes.eventually (eventually_ge_atTop (2:ℕ))] with n hn
    apply (measure_mono_ae (t := BadAngle n ∪ BadBranch n) ?_).trans (measure_union_le _ _)
    filter_upwards [hAE n hn] with w hw hNot
    exact hw.resolve_right hNot
  exact annealed_nearest_leaf_tail_of_scaled_error_along_sizes μ size hSizes D V W Good 2 1 (by norm_num) zero_le_one E hMass
    (fun n d hd => (finiteOrigin_actual_fullAreaLeafTime_depth_tail (P n) F (tree n)
      (hTree n) (times n) (hTimes n) (time n) (hTime n) d hd).le)
    (fun n d hd => finiteOrigin_actual_fullAreaLeafTime_unit_cusp_depth_tail (P n) F (tree n)
      (hTree n) (times n) (hTimes n) (time n) (hTime n) d hd)
    (show Tendsto (fun n : ℕ => ((size n:ℝ)+1)^(-(1/4):ℝ)*E n) atTop (𝓝 0) from
      original_contour_clipped_path_error_tendsto.comp hSizes)
    (fun n w hw => by
      change D n w ≤ 2*V n w+W n w+E n at hw
      rw [one_mul]
      exact hw)

private theorem original_leaf_representative_distance_of_rows
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2))
    (hZero : ∀ t, f t none = 0)
    (hRows : ∀ (t : StrictFiniteTree 0), 2 ≤ t.val.1.numLeaves →
      let D := (finiteContourOppositeVisits t.val).length
      let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
      ∃ _ : (i : Fin D) → FiniteOriginIndexedRedVisit t (F.realize t)
          (finiteOppositeVisitAt t.val i) (x i.val) (x (i.val+1)), x D = 1) :
    let Γ n := finiteCofiniteGroup F ∘ tree n
    let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times n (ω : Ω n) := actualOppositeContourLeafTimes n (tree n ω)
    let time n (q : Ω n × ℍ) := originalLeafClockTime F f (tree n q.1,q.2)
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (time n)
    let μ n := P n ⊗ₘ ρ n
    ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => μ n {w | ε < ((n:ℝ)+1)^(-(1/4):ℝ) *
      orbitDistance (Γ n w.1).val w.2.2
        (actualFiniteContourLeaf n (tree n w.1) (unitInterval.symm w.2.1))}) atTop (𝓝 0) := by
  exact original_leaf_representative_distance_of_rows_along_sizes P id tendsto_id
    F tree hTree hTreeLaw f hf hZero hRows

/-- Equations (74) and (75) on the same original finite quotient, area
sample, and rounded physical contour clock. The inverse orientation in
the ordinary horocycle readout is the exact reflection of the original
right-first traversal. The (75) height coupling is the original one. -/
theorem actual_finite_origin_Y13_physical_leaf_errors_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n, 0 < size n → Q.map (coupled n) = strictFiniteBCTreeLaw (size n))
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w))) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      ∃ hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2),
      (∀ t, f t none = 0) ∧
      let Γ n := finiteCofiniteGroup F ∘ tree n
      let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let times n (ω : Ω n) := actualOppositeContourLeafTimes (size n) (tree n ω)
      let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
        (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
      let contourTime n (q : Ω n × ℍ) := time (tree n q.1,q.2)
      let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
      let _ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
        fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n)
          (fun j => (measurable_actualOppositeContourLeafTimes (size n) j).comp (hTree n)) (contourTime n)
          ((measurable_finiteOriginContourTime F (finiteOriginIndexedContourAbscissa f)
            (fun t => (finiteOriginIndexedContourAbscissa_strictMono f t).monotone)
            (measurable_finiteOriginIndexedContourAbscissa hf)).comp
            (((hTree n).comp measurable_fst).prodMk measurable_snd))
      WeakInProbabilityToUniform P (fun n => (ρ n).fst) ∧
      (∀ ε > (0:ℝ), Tendsto (fun n : ℕ => (P n ⊗ₘ ρ n) {w | ε < ((size n:ℝ)+1)^(-(1/4):ℝ) *
        orbitDistance (Γ n w.1).val w.2.2
          (actualFiniteContourLeaf (size n) (tree n w.1) (unitInterval.symm w.2.1))}) atTop (𝓝 0)) ∧
      (∀ ε > (0:ℝ), Tendsto (fun n : ℕ => (P n ⊗ₘ ρ n) {w |
        let t := tree n w.1
        let l := finiteStrictLift F t
        let _ : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _
          (finiteCofiniteGroup F t).val.property.2
        ε < ((size n:ℝ)+1)^(-(1/4):ℝ) * Metric.infDist
          (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group w.2.2)
          (actualFiniteContourHorocycle F (size n) t (unitInterval.symm w.2.1))}) atTop (𝓝 0)) := by
  obtain ⟨f,hf,hZero,_,hRows⟩ := original_finiteOrigin_indexed_directed_red_visits F
  refine ⟨f,hf,hZero,?_⟩
  intro Γ hΓ times time contourTime ρ hMarkov
  have h75 := actual_finite_opposite_leafTime_law_of_height_and_interval_lower_along_sizes
    P size hSizes F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
    (finiteOriginIndexedContourAbscissa f) (finiteOriginIndexedContourAbscissa_strictMono f)
    (measurable_finiteOriginIndexedContourAbscissa hf)
    (actual_finite_origin_clock_interval_lower_of_rows F f hf hZero hRows)
  have h74 := original_leaf_representative_distance_of_rows_along_sizes P size hSizes F tree hTree hTreeLaw f hf hZero hRows
  refine ⟨h75,h74,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h74 ε hε)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro w hw
  let t := tree n w.1
  let l := finiteStrictLift F t
  let G := (finiteCofiniteGroup F t).val
  let _ : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ G.property.2
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let u := unitInterval.symm w.2.1
  let a := actualFiniteContourLeaf (size n) t u
  have hMem : π a ∈ actualFiniteContourHorocycle F (size n) t u := by
    unfold a actualFiniteContourLeaf actualFiniteContourHorocycle
    exact ⟨0,rfl⟩
  have hDist : Metric.infDist (π w.2.2) (actualFiniteContourHorocycle F (size n) t u) ≤
      orbitDistance G w.2.2 a :=
    (Metric.infDist_le_dist_of_mem hMem).trans_eq (WP.V5.Task2.CriticalMoving.Joint.lift_distance G l (π w.2.2) (π a))
  exact hw.trans_le (mul_le_mul_of_nonneg_left hDist (Real.rpow_nonneg (by positivity) _))

/-- The exact natural-size specialization on the original physical clock. -/
theorem actual_finite_origin_Y13_physical_leaf_errors
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n > 0, Q.map (coupled n) = strictFiniteBCTreeLaw n)
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w))) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      ∃ hf : Measurable (fun p : StrictFiniteTree 0 × ContourCornerTag => f p.1 p.2),
      (∀ t, f t none = 0) ∧
      let Γ n := finiteCofiniteGroup F ∘ tree n
      let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let times n (ω : Ω n) := actualOppositeContourLeafTimes n (tree n ω)
      let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (finiteOriginIndexedContourAbscissa f p.1)
        (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
      let contourTime n (q : Ω n × ℍ) := time (tree n q.1,q.2)
      let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
      let _ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
        fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n)
          (fun j => (measurable_actualOppositeContourLeafTimes n j).comp (hTree n)) (contourTime n)
          ((measurable_finiteOriginContourTime F (finiteOriginIndexedContourAbscissa f)
            (fun t => (finiteOriginIndexedContourAbscissa_strictMono f t).monotone)
            (measurable_finiteOriginIndexedContourAbscissa hf)).comp
            (((hTree n).comp measurable_fst).prodMk measurable_snd))
      WeakInProbabilityToUniform P (fun n => (ρ n).fst) ∧
      (∀ ε > (0:ℝ), Tendsto (fun n : ℕ => (P n ⊗ₘ ρ n) {w | ε < ((n:ℝ)+1)^(-(1/4):ℝ) *
        orbitDistance (Γ n w.1).val w.2.2
          (actualFiniteContourLeaf n (tree n w.1) (unitInterval.symm w.2.1))}) atTop (𝓝 0)) ∧
      (∀ ε > (0:ℝ), Tendsto (fun n : ℕ => (P n ⊗ₘ ρ n) {w |
        let t := tree n w.1
        let l := finiteStrictLift F t
        let _ : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _
          (finiteCofiniteGroup F t).val.property.2
        ε < ((n:ℝ)+1)^(-(1/4):ℝ) * Metric.infDist
          (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group w.2.2)
          (actualFiniteContourHorocycle F n t (unitInterval.symm w.2.1))}) atTop (𝓝 0)) := by
  obtain ⟨f,hf,hZero,_,hRows⟩ := original_finiteOrigin_indexed_directed_red_visits F
  refine ⟨f,hf,hZero,?_⟩
  intro Γ hΓ times time contourTime ρ hMarkov
  have h75 := actual_finite_opposite_leafTime_law_of_height_and_interval_lower
    P F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
    (finiteOriginIndexedContourAbscissa f) (finiteOriginIndexedContourAbscissa_strictMono f)
    (measurable_finiteOriginIndexedContourAbscissa hf)
    (actual_finite_origin_clock_interval_lower_of_rows F f hf hZero hRows)
  have h74 := original_leaf_representative_distance_of_rows P F tree hTree hTreeLaw f hf hZero hRows
  refine ⟨h75,h74,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h74 ε hε)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro w hw
  let t := tree n w.1
  let l := finiteStrictLift F t
  let G := (finiteCofiniteGroup F t).val
  let _ : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ G.property.2
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let u := unitInterval.symm w.2.1
  let a := actualFiniteContourLeaf n t u
  have hMem : π a ∈ actualFiniteContourHorocycle F n t u := by
    unfold a actualFiniteContourLeaf actualFiniteContourHorocycle
    exact ⟨0,rfl⟩
  have hDist : Metric.infDist (π w.2.2) (actualFiniteContourHorocycle F n t u) ≤
      orbitDistance G w.2.2 a :=
    (Metric.infDist_le_dist_of_mem hMem).trans_eq (WP.V5.Task2.CriticalMoving.Joint.lift_distance G l (π w.2.2) (π a))
  exact hw.trans_le (mul_le_mul_of_nonneg_left hDist (Real.rpow_nonneg (by positivity) _))

end WP.V5.Brownian.BC
