import Papers.WP.Proof.Geometry.ActualUnitCuspProjectionDepthBorel
import Papers.WP.Proof.Geometry.ActualUnitCuspCanonicalProjection
import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates

/-! Measurable distances to the true nearest foot from countably many
old physical distance tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.ActualFilledNormal

private def footMesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- A closest point can be read by allowing a small depth and error at
countably many dense anchors. Properness controls the limiting candidates. -/
theorem dist_nearest_core_le_iff_dense {X : Type*} [MetricSpace X] [ProperSpace X]
    (T : X → X) (hClosed : IsClosed (range T))
    (hNearest : ∀ x y, y ∈ range T → dist x (T x) ≤ dist x y ∧
      (dist x y = dist x (T x) → y = T x))
    (a : ℕ → X) (ha : DenseRange a) (x y : X) (t : ℝ) :
    dist (T x) y ≤ t ↔ ∀ n, ∃ i, dist (a i) (T (a i)) < footMesh n ∧
      dist x (a i) < dist x (T x) + footMesh n ∧ dist (a i) y < t + footMesh n := by
  let _ : Nonempty X := ⟨x⟩
  have hDepth (z : X) : infDist z (range T) = dist z (T z) := by
    refine le_antisymm (infDist_le_dist_of_mem (mem_range_self z)) ?_
    exact (le_infDist (range_nonempty T)).mpr fun w hw => (hNearest z w hw).1
  have hε (n : ℕ) : 0 < footMesh n := by unfold footMesh; positivity
  constructor
  · intro h n
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha (T x) (footMesh n) (hε n)
    have hi' : dist (a i) (T x) < footMesh n := by simpa only [dist_comm] using hi
    refine ⟨i,(hNearest _ _ (mem_range_self x)).1.trans_lt hi',?_,?_⟩
    · exact (dist_triangle x (T x) (a i)).trans_lt (by rw [dist_comm (T x)]; linarith)
    · exact (dist_triangle (a i) (T x) y).trans_lt (by linarith)
  · intro h
    choose i hi using h
    have hε1 (n : ℕ) : footMesh n ≤ 1 := by
      unfold footMesh
      exact (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hBall (n : ℕ) : a (i n) ∈ closedBall x (dist x (T x) + 1) := by
      apply mem_closedBall.mpr
      rw [dist_comm]
      linarith [(hi n).2.1,hε1 n]
    obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall x (dist x (T x) + 1)).tendsto_subseq hBall
    have hlim : Tendsto (fun n => footMesh (φ n)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hZero : infDist z (range T) ≤ 0 := by
      refine le_of_tendsto_of_tendsto ((continuous_infDist_pt _).continuousAt.tendsto.comp hz)
        hlim (Eventually.of_forall fun n => ?_)
      change infDist (a (i (φ n))) (range T) ≤ footMesh (φ n)
      rw [hDepth]
      exact (hi (φ n)).1.le
    have hzCore : z ∈ range T :=
      (hClosed.mem_iff_infDist_zero (range_nonempty T)).mpr (le_antisymm hZero infDist_nonneg)
    have hMin : dist x z ≤ dist x (T x) := by
      refine le_of_tendsto_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hz)
        ?_ (Eventually.of_forall fun n => (hi (φ n)).2.1.le)
      simpa using tendsto_const_nhds.add hlim
    have hEq : z = T x := (hNearest x z hzCore).2 (le_antisymm hMin (hNearest x z hzCore).1)
    rw [←hEq]
    refine le_of_tendsto_of_tendsto ((continuous_id.dist continuous_const).continuousAt.tendsto.comp hz)
      ?_ (Eventually.of_forall fun n => (hi (φ n)).2.2.le)
    simpa using tendsto_const_nhds.add hlim

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint

local instance footLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance footLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev FootOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- Distances from the canonical clipped point to any original point
are jointly Borel in the measurable family of effective groups and in
the two original lifts. The induced clipped area has the actual
boundary arclength normalization. -/
theorem exists_measurable_actual_unit_cusp_foot_dist {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a))) :
    ∃ (P : ∀ a, ParabolicCuspClass (l a).group → SL(2,ℝ))
      (T : ∀ a, FootOrbitSurface (l a).group → FootOrbitSurface (l a).group),
      (∀ a, Measurable (T a) ∧ IsClosed (range (T a)) ∧
        IsLocallyFiniteMeasure ((area (l a).group).map (T a)) ∧
        (∀ x, infDist x (range (T a)) = dist x (T a x)) ∧ IsUnitCuspProjector (l a).group (T a)) ∧
      (∀ a, Measure.map (T a) (area (l a).group) = (area (l a).group).restrict (range (T a)) +
        Measure.sum (fun c => physicalHorocycleArclength (l a).group (P a c) 1 1 (by norm_num))) ∧
      Measurable (fun q : A × ℍ × ℍ => dist
        (T q.1 (projection (l q.1).group q.2.1)) (projection (l q.1).group q.2.2)) := by
  classical
  choose g P T hClass hFrame hT hVert hId hRange hClosed hArea hRead using
    fun a => actual_complete_unit_cusp_projected_area_readout (l a).group
  have hLocal (a : A) : IsLocallyFiniteMeasure ((area (l a).group).map (T a)) := by
    refine ⟨fun o => ⟨closedBall o 1,closedBall_mem_nhds o (by norm_num),?_⟩⟩
    obtain ⟨_,hSub,hMass⟩ := hRead a (closedBall o 1) isClosed_closedBall.measurableSet
    rw [hMass]
    have hzero : ENNReal.ofReal (1 - Real.exp (-1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
    have hSwath := measure_mono (μ := area (l a).group) (hSub o 1 Subset.rfl)
    apply ENNReal.add_lt_top.mpr
    refine ⟨(measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (area_closedBall_ne_top _ o _)),?_⟩
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hzero))
      (hSwath.trans_lt (lt_top_iff_ne_top.mpr (area_closedBall_ne_top _ o _)))
  have hNear (a : A) := actual_unit_cusp_projection_nearest_unique (l a).group
    (g a) (P a) (T a) (hFrame a) (hVert a) (hId a) (hRange a)
  have hInf (a : A) (x : FootOrbitSurface (l a).group) : infDist x (range (T a)) = dist x (T a x) :=
    le_antisymm (infDist_le_dist_of_mem (mem_range_self x))
      ((le_infDist ⟨T a x,mem_range_self x⟩).mpr (fun y hy => (hNear a x y hy).1))
  have hSpec (a : A) := actual_unit_cusp_projector_spec (l a).group (g a) (P a) (T a)
    (hClass a) (hFrame a) (hVert a) (hId a) (hRange a)
  refine ⟨P,T,fun a => ⟨hT a,by rw [hRange a]; exact hClosed a,hLocal a,hInf a,hSpec a⟩,
    fun a => by rw [hRange a]; exact hArea a,?_⟩
  have hDepth := measurable_actual_unit_cusp_projection_depth G hG l g P T hClass hFrame hVert hId hRange
  let z (a : A) (p : ℍ) := projection (l a).group p
  let d (q : A × ℍ) : ℝ := dist (z q.1 q.2) (T q.1 (z q.1 q.2))
  have hd : Measurable d := hDepth
  let seq := TopologicalSpace.denseSeq ℍ
  have qDist (a : A) (p q : ℍ) : dist (z a p) (z a q) = orbitDistance (G a) p q := by
    change Metric.infDist p (MulAction.orbit (l a).group q) = _
    rw [lift_orbit (G a) (l a)]
    rfl
  have hDense (a : A) : DenseRange (z a ∘ seq) := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨w,rfl⟩ := projection_surjective (l a).group x
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq ℍ) w ε hε
    refine ⟨n,?_⟩
    change dist (z a w) (z a (seq n)) < ε
    exact (dist_projection_le (l a).group w (seq n)).trans_lt hn
  have hC (a : A) : IsClosed (range (T a)) := by rw [hRange a]; exact hClosed a
  apply measurable_of_Iic
  intro t
  let ai (i : ℕ) (q : A × ℍ × ℍ) : A × ℍ := (q.1,seq i)
  let b (q : A × ℍ × ℍ) : A × ℍ := (q.1,q.2.1)
  let d₁ (i : ℕ) (q : A × ℍ × ℍ) := orbitDistance (G q.1) q.2.1 (seq i)
  let d₂ (i : ℕ) (q : A × ℍ × ℍ) := orbitDistance (G q.1) (seq i) q.2.2
  let E (n i : ℕ) : Set (A × ℍ × ℍ) := {q |
      (d ∘ ai i) q < footMesh n ∧ d₁ i q < (d ∘ b) q + footMesh n ∧
        d₂ i q < t + footMesh n}
  have hE (n i : ℕ) : MeasurableSet (E n i) := by
    have hG' : Measurable (G ∘ (Prod.fst : A × ℍ × ℍ → A)) := hG.comp measurable_fst
    have hai : Measurable (ai i) := measurable_fst.prodMk measurable_const
    have hb : Measurable b := measurable_fst.prodMk measurable_snd.fst
    have hA : Measurable (d ∘ ai i) := hd.comp hai
    have hB : Measurable (d ∘ b) := hd.comp hb
    have hD₁ : Measurable (d₁ i) :=
      measurable_orbitDistance_of_measurable hG' measurable_snd.fst measurable_const
    have hD₂ : Measurable (d₂ i) :=
      measurable_orbitDistance_of_measurable hG' measurable_const measurable_snd.snd
    exact (measurableSet_lt hA measurable_const).inter
      ((measurableSet_lt hD₁ (hB.add measurable_const)).inter
        (measurableSet_lt hD₂ measurable_const))
  have heq : (fun q : A × ℍ × ℍ => dist (T q.1 (z q.1 q.2.1)) (z q.1 q.2.2)) ⁻¹' Iic t =
      ⋂ n, ⋃ i, E n i := by
    ext q
    simp only [mem_preimage,mem_Iic,mem_iInter,mem_iUnion,E,mem_ofPred_eq,d₁,d₂,← qDist]
    exact dist_nearest_core_le_iff_dense (T q.1) (hC q.1) (hNear q.1)
      (z q.1 ∘ seq) (hDense q.1) (z q.1 q.2.1) (z q.1 q.2.2) t
  change MeasurableSet ((fun q : A × ℍ × ℍ => dist (T q.1 (z q.1 q.2.1)) (z q.1 q.2.2)) ⁻¹' Iic t)
  rw [heq]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion (hE n))

end WP.V5.Spectral.ActualFilledNormal
