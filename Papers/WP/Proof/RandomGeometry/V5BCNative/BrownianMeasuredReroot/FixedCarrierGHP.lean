import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourMetric
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison

/-! The whole compact carrier and distinguished point are retained when
the empirical measure is replaced by the actual area measure. Weak
measure convergence is therefore sufficient for the pointed GHP limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian.MeasuredReroot

open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal Topology

def compactProbabilityCarrier {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (root : X) (μ : ProbabilityMeasure X) :
    CompactPointedMeasured where
  Carrier := X
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := root
  measure := μ.toMeasure
  compact := inferInstance
  finite := inferInstance

private theorem levyProkhorovDist_map_close {X Y : Type*}
    [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X) (f g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (δ : ℝ) (hδ : 0≤δ) (hclose : ∀ x, dist (f x) (g x) ≤ δ) :
    levyProkhorovDist (μ.map f).toMeasure (μ.map g).toMeasure ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε A hε hA
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply hf hA,Measure.map_apply hg isOpen_thickening.measurableSet]
  apply le_add_right (measure_mono (μ:=μ.toMeasure) ?_)
  intro x hx
  exact mem_thickening_iff.mpr ⟨f x,hx,(dist_comm (g x) (f x)).trans_le (hclose x) |>.trans_lt hε⟩

/-- On a single whole compact geometry, weak convergence of probability
measures yields convergence of the exact rooted measured compact classes. -/
theorem compact_probability_carrier_tendsto {X : Type}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (root : X) (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => toCompactGHP (compactProbabilityCarrier root (ν n)))
      atTop (𝓝 (toCompactGHP (compactProbabilityCarrier root μ))) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε/4
  have hδ : 0<δ := by dsimp only [δ]; positivity
  let _ : Nonempty X := ⟨root⟩
  obtain ⟨m,hM⟩ := finite_sphere_contour_common_metric (X:=X) (Y:=X) (I:=X)
    id id Function.surjective_id 0 0 δ le_rfl le_rfl hδ
    (fun x => ⟨x,by simp⟩) (fun x y => by simp)
  let _ : MetricSpace (X ⊕ X) := m
  let _ : TopologicalSpace (X ⊕ X) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨hL,hR,hClose,_,hHaus⟩ := hM
  let U := compactProbabilityCarrier root μ
  let _ : MeasurableSpace (X ⊕ X) := RadialClass.originalSumBorel U.toPointedMeasured U.toPointedMeasured
  let _ : OpensMeasurableSpace (X ⊕ X) := ⟨by
    unfold borel
    apply MeasurableSpace.generateFrom_le
    intro S hS
    exact RadialClass.originalSumBorel_of_open_preimages U.toPointedMeasured U.toPointedMeasured S (hS.preimage hL.continuous)
      (hS.preimage hR.continuous)⟩
  let l : X → X ⊕ X := Sum.inl
  let k : X → X ⊕ X := Sum.inr
  have hL' : Isometry l := hL
  have hR' : Isometry k := hR
  have hl : Measurable l := RadialClass.originalSumBorel_inl_measurable U.toPointedMeasured U.toPointedMeasured
  have hk : Measurable k := RadialClass.originalSumBorel_inr_measurable U.toPointedMeasured U.toPointedMeasured
  let _ : CompactSpace (X ⊕ X) := by
    have hC : IsCompact (range l ∪ range k) :=
      (isCompact_range hL'.continuous).union (isCompact_range hR'.continuous)
    have he : range l ∪ range k = univ := by
      ext a
      cases a <;> simp [l,k]
    rw [he] at hC
    exact isCompact_univ_iff.mp hC
  have hCross (x : X) : dist (l x) (k x) = δ := by simpa only [id_eq,zero_div,zero_add] using hClose x
  have hHaus' : hausdorffDist (range l) (range k) ≤ δ := by
    simpa only [zero_div,zero_add] using hHaus
  let μL := μ.map l
  let μR := μ.map k
  let νR (n : ℕ) := (ν n).map k
  have hNear : levyProkhorovDist μL.toMeasure μR.toMeasure ≤ δ :=
    levyProkhorovDist_map_close μ l k hl hk
      δ hδ.le (fun x => (hCross x).le)
  have hRμ : Tendsto νR atTop (𝓝 μR) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro H
    let H' := H.compContinuous ⟨k,hR'.continuous⟩
    have hTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h H'
    have hInt (ν' : ProbabilityMeasure X) :
        (∫ x, H x ∂(ν'.map k).toMeasure) = ∫ x, H' x ∂ν'.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,integral_map hk.aemeasurable H.continuous.measurable.aestronglyMeasurable]
      rfl
    simpa only [νR,μR,hInt] using hTest
  have hWeak := ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω:=X ⊕ X)).continuousAt.tendsto.comp hRμ)
  have hTo := (tendsto_iff_dist_tendsto_zero.mp hWeak)
  have hLP : Tendsto (fun n => levyProkhorovDist (νR n).toMeasure μR.toMeasure) atTop (𝓝 0) := hTo
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLP.eventually (gt_mem_nhds hδ))
  refine ⟨N,?_⟩
  intro n hn
  let V := compactProbabilityCarrier root (ν n)
  change dist (toCompactGHP V) (toCompactGHP U) < ε
  rw [dist_comm]
  change compactGHPDistance (toCompactGHP U) (toCompactGHP V) < ε
  have hRep : compactGHPDistance (toCompactGHP U) (toCompactGHP V) =
      compactGHP U.toPointedMeasured V.toPointedMeasured := CompactGHPQuotient.representative_inf_eq U V
  rw [hRep]
  have hC : compactGHP U.toPointedMeasured V.toPointedMeasured ≤
      commonAmbientGHPCost U.toPointedMeasured V.toPointedMeasured m := by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨s,_,rfl⟩
      unfold commonAmbientGHPCost
      exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg
    · exact ⟨m,⟨hL,hR⟩,rfl⟩
  apply hC.trans_lt
  unfold commonAmbientGHPCost
  dsimp only [U,V,compactProbabilityCarrier]
  change dist (l root) (k root) + hausdorffDist (range l) (range k) +
    levyProkhorovDist (μ.toMeasure.map l) ((ν n).toMeasure.map k) < ε
  rw [hCross,← ProbabilityMeasure.toMeasure_map,← ProbabilityMeasure.toMeasure_map]
  have hTri := levyProkhorovDist_triangle μL.toMeasure μR.toMeasure (νR n).toMeasure
  rw [levyProkhorovDist_comm μR.toMeasure (νR n).toMeasure] at hTri
  change δ + hausdorffDist (range l) (range k) +
    levyProkhorovDist μL.toMeasure (νR n).toMeasure < ε
  dsimp only [δ] at *
  linarith only [hTri,hN n hn,hNear,hHaus']

end WP.V5.Brownian.MeasuredReroot
