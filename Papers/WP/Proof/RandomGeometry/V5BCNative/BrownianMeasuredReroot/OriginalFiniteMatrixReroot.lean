import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalEmpiricalBorel
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Le Gall's finite marked distance-matrix identity determines the
original area rerooting law on the whole contour sphere. Extra independent
marks approximate the metric carrier while the retained empirical masses
keep their original multiplicities. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot

private theorem contour_time_ball_volume_pos (x : I) (r : ℝ) (hr : 0<r) :
    0 < (volume : Measure I) (ball x r) := by
  let l := max 0 ((x:ℝ)-r/2)
  let u := min 1 ((x:ℝ)+r/2)
  have hxy : l < u := by
    have h₀ := x.property.1
    have h₁ := x.property.2
    change max 0 ((x:ℝ)-r/2) < min 1 ((x:ℝ)+r/2)
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  have hl : l ∈ I := ⟨le_max_left _ _, hxy.le.trans (min_le_left _ _)⟩
  have hu : u ∈ I := ⟨hl.1.trans hxy.le,min_le_left _ _⟩
  let L : I := ⟨l,hl⟩
  let U : I := ⟨u,hu⟩
  have hSub : Icc L U ⊆ ball x r := by
    intro y hy
    change |(y:ℝ)-(x:ℝ)| < r
    have hy₁ : l ≤ (y:ℝ) := hy.1
    have hy₂ : (y:ℝ) ≤ u := hy.2
    apply abs_lt.mpr
    exact ⟨by linarith [le_max_right (0:ℝ) ((x:ℝ)-r/2)],
      by linarith [min_le_right (1:ℝ) ((x:ℝ)+r/2)]⟩
  have hPos : 0 < (volume : Measure I) (Icc L U) := by
    rw [unitInterval.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  exact hPos.trans_le (measure_mono hSub)

/-- The auxiliary contour times already used in the empirical area laws
visit a dense subset of the actual unit contour almost surely. -/
theorem contourMarkLaw_ae_dense_range : ∀ᵐ w ∂contourMarkLaw, DenseRange w := by
  filter_upwards [empirical_contour_time_law_tendsto] with w hWeak
  apply dense_iff_closure_eq.mpr
  apply eq_univ_of_forall
  intro x
  by_contra hx
  let U := (closure (range w))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU x hx
  have hAvoid (i : ℕ) : w i ∉ U := fun hi => hi (subset_closure (mem_range_self i))
  have hZero (n : ℕ) : ((empirical w n).toMeasure) U=0 := by
    change (((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (w i)) U = 0
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [Measure.dirac_apply' _ hU.measurableSet,hAvoid]
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hU
  simp only [hZero,liminf_const] at hPort
  exact (not_lt_of_ge hPort) ((contour_time_ball_volume_pos x r hr).trans_le (measure_mono hBall))

end WP.V5.Brownian.MeasuredReroot



noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Local.BallBorel

abbrev MarkedVolumeSamples := (LifetimeLabelPaths × I) × (ℕ → I)

private def contourMatrixTimes (m : ℕ) (w : MarkedVolumeSamples) (i : Fin (m+2)) : I :=
  Fin.cases w.1.2 (fun j : Fin (m+1) => w.2 j.val) i

private theorem measurable_contourMatrixTimes (m : ℕ) (i : Fin (m+2)) :
    Measurable (fun w : MarkedVolumeSamples => contourMatrixTimes m w i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst.snd
  · exact (measurable_pi_apply j.val).comp measurable_snd

private def contourMatrixPoints (m : ℕ) (w : MarkedVolumeSamples) (i : Fin (m+2)) :
    FiniteCodeSpace 1 w.1.1.1 w.1.1.2 := unitContourProjection w.1.1 (contourMatrixTimes m w i)

/-- The published finite marked identity is read on the original contour
quotient, with coordinate zero the root and the other coordinates the
original independent volume marks. -/
def originalContourDistanceMatrix (m : ℕ) (w : MarkedVolumeSamples) :
    Fin (m+2) → Fin (m+2) → ℝ := fun i j => dist (contourMatrixPoints m w i) (contourMatrixPoints m w j)

theorem measurable_originalContourDistanceMatrix (m : ℕ) :
    Measurable (originalContourDistanceMatrix m) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hPair : Measurable (fun w : MarkedVolumeSamples =>
      ((w.1.1,contourMatrixTimes m w i,contourMatrixTimes m w j) : MarkedContourPaths 1)) :=
    measurable_fst.fst.prodMk ((measurable_contourMatrixTimes m i).prodMk (measurable_contourMatrixTimes m j))
  let distance (q : MarkedContourPaths 1) : ℝ :=
    (chainEDistance (finiteTreeSame 1 q.1.1) (finiteCost 1 q.1.2) q.2.1 q.2.2).toReal
  have hDist : Measurable distance :=
    ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
  change Measurable (fun w : MarkedVolumeSamples =>
    distance (w.1.1,contourMatrixTimes m w i,contourMatrixTimes m w j))
  exact hDist.comp hPair

private def resetContourRoot (w : MarkedVolumeSamples) : MarkedVolumeSamples := ((w.1.1,0),w.2)

private theorem measurable_resetContourRoot : Measurable resetContourRoot :=
  (measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd

/-- Le Gall's finite multipointed invariance on the original duration-one
Brownian sphere path marginal, in its distance-matrix readout. -/
def OriginalFiniteRerootMatrices (μ : Measure LifetimeLabelPaths) : Prop :=
  let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
  ∀ m : ℕ, P.map (originalContourDistanceMatrix m ∘ resetContourRoot) =
    P.map (originalContourDistanceMatrix m)


/-- Rotation of the unit contour, with the wrap point represented by the
right endpoint. The two endpoint times represent the same snake root. -/
def finiteContourRotate (r t : I) : I :=
  ⟨if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1, by
    have hr₀ := r.property.1
    have hr₁ := r.property.2
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    split <;> constructor <;> linarith⟩

theorem finiteContourRotate_zero (r : I) : finiteContourRotate r 0 = r := by
  apply Subtype.ext
  simp [finiteContourRotate, r.property.2]

theorem measurable_finiteContourRotate (r : I) : Measurable (finiteContourRotate r) := by
  apply Measurable.subtype_mk
  exact (measurable_const.add measurable_subtype_coe).ite
    (measurableSet_le (measurable_const.add measurable_subtype_coe) measurable_const)
    ((measurable_const.add measurable_subtype_coe).sub measurable_const)

theorem measurePreserving_finiteContourRotate (r : I) :
    MeasurePreserving (finiteContourRotate r) (volume : Measure I) volume := by
  refine ⟨measurable_finiteContourRotate r, ?_⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_finiteContourRotate r) measurableSet_Iic, unitInterval.volume_Iic]
  let b : I := ⟨1 - (r : ℝ), by constructor <;> linarith [r.property.1, r.property.2]⟩
  by_cases hrx : (r : ℝ) ≤ x
  · let a : I := ⟨(x : ℝ) - r, by constructor <;> linarith [r.property.1, x.property.2]⟩
    have hab : a ≤ b := by
      change (x : ℝ) - r ≤ 1 - r
      linarith [x.property.2]
    have hset : finiteContourRotate r ⁻¹' Iic x = Iic a ∪ Ioi b := by
      ext t
      change (if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1) ≤ x ↔
        (t : ℝ) ≤ (x : ℝ) - r ∨ 1 - (r : ℝ) < t
      split_ifs with h
      · have hn : ¬1 - (r : ℝ) < t := by linarith
        rw [or_iff_left hn]
        constructor <;> intro ht <;> linarith
      · have ht := t.property.2
        constructor
        · exact fun _ => Or.inr (by linarith)
        · intro _
          linarith
    have hd : Disjoint (Iic a) (Ioi b) := disjoint_left.mpr fun _ ht hb =>
      not_lt_of_ge ((le_trans ht hab) : _ ≤ b) hb
    rw [hset, measure_union hd measurableSet_Ioi, unitInterval.volume_Iic, unitInterval.volume_Ioi]
    change ENNReal.ofReal ((x : ℝ) - r) + ENNReal.ofReal (1 - (1 - (r : ℝ))) = ENNReal.ofReal x
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hrx) (by linarith [r.property.1])]
    congr 1
    ring
  · let a : I := ⟨1 - (r : ℝ) + x, by
      constructor <;> linarith [r.property.2, x.property.1]⟩
    have hset : finiteContourRotate r ⁻¹' Iic x = Ioc b a := by
      ext t
      change (if (r : ℝ) + t ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1) ≤ x ↔
        1 - (r : ℝ) < t ∧ (t : ℝ) ≤ 1 - (r : ℝ) + x
      split_ifs with h <;> constructor
      · intro ht
        exfalso
        linarith [t.property.1]
      · rintro ⟨ht, _⟩
        exfalso
        linarith
      · exact fun ht => ⟨by linarith, by linarith⟩
      · exact fun ht => by linarith [ht.2]
    rw [hset, unitInterval.volume_Ioc]
    change ENNReal.ofReal (1 - (r : ℝ) + x - (1 - (r : ℝ))) = ENNReal.ofReal x
    congr 1
    ring

/-- The precise fixed-time classical input on the original duration-one
snake head. For each r the deterministic recoding preserves the snake law
and takes its D* distances to the same distances at the rotated times.
See Le Gall, arXiv:1704.08987, §3.2, the remark after Lemma 6, and (14). -/
def OriginalFiniteContourReroot (μ : Measure LifetimeLabelPaths) : Prop :=
  ∀ r : I, ∃ R : LifetimeLabelPaths → LifetimeLabelPaths, Measurable R ∧ μ.map R = μ ∧
    ∀ᵐ w ∂μ, ∀ s t : I,
      chainEDistance (finiteTreeSame 1 (R w).1) (finiteCost 1 (R w).2) s t =
        chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2)
          (finiteContourRotate r s) (finiteContourRotate r t)

private def rootedContourMatrix (m : ℕ) (r : I) (p : LifetimeLabelPaths × (ℕ → I)) :=
  originalContourDistanceMatrix m ((p.1,r),p.2)

private theorem measurable_rootedContourMatrix (m : ℕ) :
    Measurable (fun p : I × (LifetimeLabelPaths × (ℕ → I)) => rootedContourMatrix m p.1 p.2) := by
  let read (p : I × (LifetimeLabelPaths × (ℕ → I))) : MarkedVolumeSamples :=
    ((p.2.1,p.1),p.2.2)
  have hRead : Measurable read :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
  change Measurable (originalContourDistanceMatrix m ∘ read)
  exact (measurable_originalContourDistanceMatrix m).comp hRead

set_option maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem measurable_rootedContourMatrix_at (m : ℕ) (r : I) :
    Measurable (rootedContourMatrix m r) := by
  let read (p : LifetimeLabelPaths × (ℕ → I)) : MarkedVolumeSamples := ((p.1,r),p.2)
  have hRead : Measurable read :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  change Measurable (originalContourDistanceMatrix m ∘ read)
  exact (measurable_originalContourDistanceMatrix m).comp hRead

private def rotateContourMarks (r : I) (a : ℕ → I) (i : ℕ) : I :=
  finiteContourRotate r (a i)

private theorem measurable_rotateContourMarks (r : I) : Measurable (rotateContourMarks r) :=
  measurable_pi_iff.mpr fun i => (measurable_finiteContourRotate r).comp (measurable_pi_apply i)

private theorem map_rotateContourMarks (r : I) :
    contourMarkLaw.map (rotateContourMarks r) = contourMarkLaw := by
  unfold contourMarkLaw rotateContourMarks
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_finiteContourRotate r)]
  simp only [(measurePreserving_finiteContourRotate r).map_eq]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rootedContourMatrix_rotate
    (m : ℕ) (r : I) (a : ℕ → I) (w v : LifetimeLabelPaths)
    (hDist : ∀ s t : I, chainEDistance (finiteTreeSame 1 v.1) (finiteCost 1 v.2) s t =
      chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2)
        (finiteContourRotate r s) (finiteContourRotate r t)) :
    rootedContourMatrix m 0 (v,a) = rootedContourMatrix m r (w,rotateContourMarks r a) := by
  funext i j
  let u (k : Fin (m+2)) := contourMatrixTimes m ((v,0),a) k
  let t (k : Fin (m+2)) := contourMatrixTimes m ((w,r),rotateContourMarks r a) k
  have hTime (k : Fin (m+2)) : finiteContourRotate r (u k) = t k := by
    refine Fin.cases ?_ (fun _ => rfl) k
    exact finiteContourRotate_zero r
  change (chainEDistance (finiteTreeSame 1 v.1) (finiteCost 1 v.2) (u i) (u j)).toReal =
    (chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2) (t i) (t j)).toReal
  rw [hDist, hTime i, hTime j]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem map_rootedContourMatrix_of_contour_reroot
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (hSource : OriginalFiniteContourReroot μ) (m : ℕ) (r : I) :
    (μ.prod contourMarkLaw).map (rootedContourMatrix m 0) =
      (μ.prod contourMarkLaw).map (rootedContourMatrix m r) := by
  obtain ⟨R, hR, hLaw, hDist⟩ := hSource r
  let N := μ.prod contourMarkLaw
  let step := rotateContourMarks r
  have hStep : Measurable step := measurable_rotateContourMarks r
  have hRProd : N.map (Prod.map R id) = N := by
    rw [← Measure.map_prod_map _ _ hR measurable_id, hLaw, Measure.map_id]
  have hStepProd : N.map (Prod.map id step) = N := by
    rw [← Measure.map_prod_map _ _ measurable_id hStep, Measure.map_id, map_rotateContourMarks]
  have hAt := measurable_rootedContourMatrix_at m
  calc
    N.map (rootedContourMatrix m 0) = N.map (rootedContourMatrix m 0 ∘ Prod.map R id) := by
      rw [← Measure.map_map (hAt 0) (hR.prodMap measurable_id), hRProd]
    _ = N.map (rootedContourMatrix m r ∘ Prod.map id step) := by
      apply Measure.map_congr
      have hAE := Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=contourMarkLaw) |>.ae hDist
      filter_upwards [hAE] with a ha
      exact rootedContourMatrix_rotate m r a.2 a.1 (R a.1) ha
    _ = N.map (rootedContourMatrix m r) := by
      rw [← Measure.map_map (hAt r) (measurable_id.prodMap hStep), hStepProd]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The fixed-time source implies the exact original independent uniform
root law with every finite family of auxiliary volume marks. -/
theorem originalFiniteRerootMatrices_of_contour_reroot
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (hSource : OriginalFiniteContourReroot μ) : OriginalFiniteRerootMatrices μ := by
  intro m
  let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
  let N := μ.prod contourMarkLaw
  let arrange : MarkedVolumeSamples → I × (LifetimeLabelPaths × (ℕ → I)) :=
    fun p => (p.1.2,p.1.1,p.2)
  have hArrange : MeasurePreserving arrange P ((volume : Measure I).prod N) :=
    (measurePreserving_prodAssoc (volume : Measure I) μ contourMarkLaw).comp
      ((Measure.measurePreserving_swap (μ:=μ) (ν:=(volume : Measure I))).prod
        (MeasurePreserving.id contourMarkLaw))
  let left (p : I × (LifetimeLabelPaths × (ℕ → I))) := rootedContourMatrix m 0 p.2
  let right (p : I × (LifetimeLabelPaths × (ℕ → I))) := rootedContourMatrix m p.1 p.2
  have hAt := measurable_rootedContourMatrix_at m
  have hLeft : Measurable left := (hAt 0).comp measurable_snd
  have hRight : Measurable right := measurable_rootedContourMatrix m
  change P.map (left ∘ arrange) = P.map (right ∘ arrange)
  rw [← Measure.map_map hLeft hArrange.measurable,
    ← Measure.map_map hRight hArrange.measurable, hArrange.map_eq]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hLeft hs, Measure.map_apply hRight hs,
    Measure.prod_apply (hs.preimage hLeft), Measure.prod_apply (hs.preimage hRight)]
  refine lintegral_congr fun r => ?_
  change N (rootedContourMatrix m 0 ⁻¹' s) = N (rootedContourMatrix m r ⁻¹' s)
  rw [← Measure.map_apply (hAt 0) hs, ← Measure.map_apply (hAt r) hs,
    map_rootedContourMatrix_of_contour_reroot μ hSource m r]

private def contourRoundMatrix (m : ℕ) (ε : ℝ) (hε : 0<ε) (w : MarkedVolumeSamples) :
    FiniteDistanceMatrix (m+2) := roundedDistanceMatrix (contourMatrixPoints m w) ε hε

private theorem measurable_contourRoundMatrix (m : ℕ) (ε : ℝ) (hε : 0<ε) :
    Measurable (contourRoundMatrix m ε hε) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hMeasure : Measurable (fun w : MarkedVolumeSamples => originalContourDistanceMatrix m w i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_originalContourDistanceMatrix m))
  exact (Nat.measurable_ceil.comp (hMeasure.div_const ε)).add
    (measurable_const : Measurable (fun _ : MarkedVolumeSamples => if i = j then (0 : ℕ) else 1))

private theorem map_roundContour_eq_of_originalMatrix (μ : Measure LifetimeLabelPaths)
    (hSource : OriginalFiniteRerootMatrices μ) (m : ℕ) (ε : ℝ) (hε : 0<ε) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    P.map (contourRoundMatrix m ε hε ∘ resetContourRoot) = P.map (contourRoundMatrix m ε hε) := by
  intro P
  let f (d : Fin (m+2) → Fin (m+2) → ℝ) (i j : Fin (m+2)) := ⌈d i j / ε⌉₊ + if i = j then 0 else 1
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have h : Measurable (fun d : Fin (m+2) → Fin (m+2) → ℝ => d i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (Nat.measurable_ceil.comp (h.div_const ε)).add measurable_const
  have hEmbed : MeasurableEmbedding (fun d : FiniteDistanceMatrix (m+2) => d.val) := by
    apply MeasurableEmbedding.subtype_coe
    exact (Set.to_countable _).measurableSet
  apply hEmbed.map_injective
  rw [Measure.map_map measurable_subtype_coe ((measurable_contourRoundMatrix m ε hε).comp measurable_resetContourRoot),
    Measure.map_map measurable_subtype_coe (measurable_contourRoundMatrix m ε hε)]
  change P.map (f ∘ (originalContourDistanceMatrix m ∘ resetContourRoot)) = P.map (f ∘ originalContourDistanceMatrix m)
  rw [← Measure.map_map hf ((measurable_originalContourDistanceMatrix m).comp measurable_resetContourRoot),
    ← Measure.map_map hf (measurable_originalContourDistanceMatrix m),hSource m]

end WP.V5.Brownian.MeasuredReroot



namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Local.BallBorel

private def markLabel (n k i : ℕ) : Fin (n+k+2) :=
  ⟨i % (n+1) + 1,by have hi : i % (n+1) < n+1 := Nat.mod_lt i (by omega); omega⟩

private theorem contourMatrixPoints_markLabel (w : MarkedVolumeSamples) (n k i : ℕ) :
    contourMatrixPoints (n+k) w (markLabel n k i) = unitContourProjection w.1.1 (w.2 (i % (n+1))) := by
  have he : markLabel n k i = (⟨i % (n+1),by have hi : i % (n+1) < n+1 := Nat.mod_lt i (by omega); omega⟩ : Fin (n+k+1)).succ :=
    Fin.ext rfl
  rw [he]
  rfl

private theorem empirical_measure_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : ℕ → A) (b : ℕ → B) (f : A → B) (hf : Measurable f) (n : ℕ)
    (h : ∀ i < n+1, f (a i) = b i) :
    (empirical a n).toMeasure.map f = (empirical b n).toMeasure := by
  classical
  ext S hS
  rw [Measure.map_apply hf hS]
  change (((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (a i)) (f ⁻¹' S) =
    (((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (b i)) S
  simp only [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Measure.dirac_apply' _ (hf hS),Measure.dirac_apply' _ hS]
  change (if f (a i) ∈ S then 1 else 0) = if b i ∈ S then 1 else 0
  rw [h i (Finset.mem_range.mp hi)]

private def empiricalContourApprox (n k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (w : MarkedVolumeSamples) : CompactPointedMeasured :=
  let η := ε / ((n+k+2 : ℕ) : ℝ)
  let ν := (empirical (markLabel n k) n).toMeasure
  finiteMeasuredBall (n+k+1) ε hε (contourRoundMatrix (n+k) ε hε w) (roundedWeights ν η) η

private theorem empiricalContourApprox_measurable (n k : ℕ) (ε : ℝ) (hε : 0<ε) :
    Measurable (fun w => toCompactGHP (empiricalContourApprox n k ε hε w)) := by
  let η := ε / ((n+k+2 : ℕ) : ℝ)
  let ν := (empirical (markLabel n k) n).toMeasure
  let g : FiniteDistanceMatrix (n+k+2) → CompactGHP :=
    fun m => toCompactGHP (finiteMeasuredBall (n+k+1) ε hε m (roundedWeights ν η) η)
  exact (measurable_of_countable g).comp (measurable_contourRoundMatrix (n+k) ε hε)

private theorem actual_contour_eventually_finite_label_net (w : MarkedVolumeSamples)
    (hDense : DenseRange w.2) (n : ℕ) (a : ℝ) (ha : 0<a) :
    ∀ᶠ k : ℕ in atTop, ∃ label : I → Fin (n+k+2), Measurable label ∧
      ∀ t : I, dist (unitContourProjection w.1.1 t) (contourMatrixPoints (n+k) w (label t)) ≤ a := by
  have hUniform := CompactSpace.uniformContinuous_of_continuous (continuous_unitContourProjection w.1.1)
  obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuous_iff.mp hUniform a ha
  obtain ⟨j,centers,assign,_hRoot,hAssign,hNear⟩ := exists_borel_finite_net (0:I) (half_pos hδ)
  have hHit (i : Fin (j+1)) : ∃ k, dist (centers i) (w.2 k) < δ/2 := by
    obtain ⟨y,⟨k,rfl⟩,hy⟩ := (show Dense (range w.2) from hDense).exists_dist_lt (centers i) (half_pos hδ)
    exact ⟨k,by simpa only [dist_comm] using hy⟩
  choose hit hHit using hHit
  let K := Finset.univ.sup hit
  filter_upwards [eventually_ge_atTop K] with k hk
  let tag (j : Fin (j+1)) : Fin (n+k+1) := ⟨hit j,by
    have hj : hit j ≤ K := Finset.le_sup (f := hit) (Finset.mem_univ _)
    omega⟩
  let label : I → Fin (n+k+2) := fun u => (tag (assign u)).succ
  refine ⟨label, (measurable_of_countable (fun i => (tag i).succ)).comp hAssign, ?_⟩
  intro t
  have ht : dist t (w.2 (hit (assign t))) < δ := by
    have hl := hNear t
    have hr := hHit (assign t)
    have hh := dist_triangle t (centers (assign t)) (w.2 (hit (assign t)))
    linarith
  change dist (unitContourProjection w.1.1 t) (unitContourProjection w.1.1 (w.2 (hit (assign t)))) ≤ a
  exact (hClose ht).le

private theorem empiricalContourApprox_cost (n k : ℕ) (ε a : ℝ) (hε : 0<ε) (ha : 0<a)
    (hεa : ε ≤ a) (w : MarkedVolumeSamples)
    (timeTag : I → Fin (n+k+2)) (hTag : Measurable timeTag)
    (hNear : ∀ t : I, dist (unitContourProjection w.1.1 t) (contourMatrixPoints (n+k) w (timeTag t)) ≤ a) :
    compactGHP (contourProbabilityCarrier w.1 (empirical w.2 n)).toPointedMeasured
      (empiricalContourApprox n k ε hε w).toPointedMeasured ≤ 5*a := by
  let X := contourProbabilityCarrier w.1 (empirical w.2 n)
  let Y := empiricalContourApprox n k ε hε w
  let φ : I → X := unitContourProjection w.1.1
  let f : Fin (n+k+2) → X := contourMatrixPoints (n+k) w
  let g : Fin (n+k+2) → Y := id
  let u : I ⊕ ℕ → X := Sum.elim φ (fun i => φ (w.2 (i % (n+1))))
  let label : I ⊕ ℕ → Fin (n+k+2) := Sum.elim timeTag (markLabel n k)
  let mark : ℕ → I ⊕ ℕ := Sum.inr
  let μ : Measure (I ⊕ ℕ) := (empirical mark n).toMeasure
  let ν : Measure (Fin (n+k+2)) := (empirical (markLabel n k) n).toMeasure
  have hφ : Measurable φ := (continuous_unitContourProjection w.1.1).measurable
  have hu : Measurable u := hφ.sumElim (measurable_of_countable _)
  have hl : Measurable (g ∘ label) := ((measurable_of_countable g).comp (hTag.sumElim (measurable_of_countable _)))
  have hX : μ.map u = X.measure := by
    change μ.map u = ((empirical w.2 n).map φ).toMeasure
    rw [ProbabilityMeasure.toMeasure_map]
    have he := empirical_measure_map_eq mark (fun i => φ (w.2 i)) u hu n
      (fun i hi => by change φ (w.2 (i % (n+1))) = _; rw [Nat.mod_eq_of_lt hi])
    exact he.trans (empirical_measure_map_eq w.2 (fun i => φ (w.2 i)) φ hφ n (fun _ _ => rfl)).symm
  have hY : μ.map (g ∘ label) = ν :=
    empirical_measure_map_eq mark (markLabel n k) (g ∘ label) hl n (fun _ _ => rfl)
  apply compactGHP_le_of_label_approximation X Y μ u label f g 0 ha rfl rfl ?_ ?_
    Function.surjective_id ?_ hu hl hX ?_
  · intro i j
    exact (abs_dist_sub_roundedDistanceMatrix f ε hε i j).trans (by linarith)
  · intro x
    obtain ⟨t,ht⟩ := finiteCodeProjection_surjective 1 w.1.1.1 w.1.1.2 x
    exact ⟨.inl t, ht⟩
  · intro z
    rcases z with t | i
    · exact hNear t
    · change dist (φ (w.2 (i % (n+1)) )) (contourMatrixPoints (n+k) w (markLabel n k i)) ≤ a
      rw [contourMatrixPoints_markLabel]
      change dist (φ (w.2 (i % (n+1)))) (φ (w.2 (i % (n+1)))) ≤ a
      simpa only [dist_self] using ha.le
  · intro S _
    rw [hY]
    have h := roundedMeasure_comparison_totalMesh ν hε S
    exact ⟨h.1,h.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hεa))⟩

end WP.V5.Brownian.MeasuredReroot



namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Local.BallBorel
open scoped ProbabilityTheory

private def empiricalContourMesh (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

private theorem empiricalContourMesh_pos (k : ℕ) : 0 < empiricalContourMesh k := by
  unfold empiricalContourMesh
  positivity

private def roundedOriginalEmpirical (n k : ℕ) (w : MarkedVolumeSamples) : CompactGHP :=
  toCompactGHP (empiricalContourApprox n k (empiricalContourMesh k) (empiricalContourMesh_pos k) w)

private theorem measurable_roundedOriginalEmpirical (n k : ℕ) : Measurable (roundedOriginalEmpirical n k) :=
  empiricalContourApprox_measurable n k _ (empiricalContourMesh_pos k)

private theorem roundedOriginalEmpirical_tendsto (n : ℕ) (w : MarkedVolumeSamples)
    (hDense : DenseRange w.2) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    Tendsto (fun k => roundedOriginalEmpirical n k w) atTop
      (𝓝 (empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply Metric.tendsto_nhds.mpr
  intro b hb
  let a := b/10
  have ha : 0<a := by dsimp [a]; positivity
  have hE : Tendsto empiricalContourMesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hE.eventually (gt_mem_nhds ha),actual_contour_eventually_finite_label_net w hDense n a ha] with k hk hNet
  obtain ⟨tag,hTag,hNear⟩ := hNet
  have hCost := empiricalContourApprox_cost n k _ a (empiricalContourMesh_pos k) ha hk.le w tag hTag hNear
  let X := contourProbabilityCarrier w.1 (empirical w.2 n)
  let Y := empiricalContourApprox n k (empiricalContourMesh k) (empiricalContourMesh_pos k) w
  change dist (toCompactGHP Y) (toCompactGHP X) < b
  have he : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured := CompactGHPQuotient.representative_inf_eq X Y
  rw [dist_comm,CompactProper.compactClassMetric_dist,he]
  exact hCost.trans_lt (by dsimp [a]; linarith)

private theorem map_roundedOriginalEmpirical_eq_of_originalMatrix (μ : Measure LifetimeLabelPaths)
    (hSource : OriginalFiniteRerootMatrices μ) (n k : ℕ) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    P.map (roundedOriginalEmpirical n k ∘ resetContourRoot) = P.map (roundedOriginalEmpirical n k) := by
  intro P
  let ε := empiricalContourMesh k
  let hε := empiricalContourMesh_pos k
  let η := ε / ((n+k+2 : ℕ) : ℝ)
  let ν := (empirical (markLabel n k) n).toMeasure
  let read (m : FiniteDistanceMatrix (n+k+2)) :=
    toCompactGHP (finiteMeasuredBall (n+k+1) ε hε m (roundedWeights ν η) η)
  have hRead : Measurable read := measurable_of_countable _
  let round := contourRoundMatrix (n+k) ε hε
  have hRound : Measurable round := measurable_contourRoundMatrix _ _ _
  change P.map (read ∘ (round ∘ resetContourRoot)) = P.map (read ∘ round)
  rw [←Measure.map_map hRead (hRound.comp measurable_resetContourRoot),←Measure.map_map hRead hRound,
    map_roundContour_eq_of_originalMatrix μ hSource (n+k) ε hε]

/-- The published finite distance-matrix law determines the original
empirical whole-carrier law. Additional marks approximate the metric
carrier. The first `n+1` samples keep their original empirical masses,
including repetitions. -/
theorem original_empirical_reroot_of_finite_distance_matrices (μ : Measure LifetimeLabelPaths)
    [IsProbabilityMeasure μ] (hSource : OriginalFiniteRerootMatrices μ) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    ∀ n : ℕ, P.map (fun w : MarkedVolumeSamples => empiricalUnitSphereAt w.1.1 0 w.2 n) =
      P.map (fun w : MarkedVolumeSamples => empiricalUnitSphereAt w.1.1 w.1.2 w.2 n) := by
  intro P n
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let A (k : ℕ) := roundedOriginalEmpirical n k ∘ resetContourRoot
  let B (k : ℕ) := roundedOriginalEmpirical n k
  let G (w : MarkedVolumeSamples) := empiricalUnitSphereAt w.1.1 w.1.2 w.2 n
  let F := G ∘ resetContourRoot
  have hG : Measurable G := measurable_empiricalUnitSphereAt n
  have hF : Measurable F := hG.comp measurable_resetContourRoot
  have hB (k : ℕ) : Measurable (B k) := measurable_roundedOriginalEmpirical n k
  have hA (k : ℕ) : Measurable (A k) := (hB k).comp measurable_resetContourRoot
  have hDense : ∀ᵐ w ∂P, DenseRange w.2 := by
    have hPres : MeasurePreserving Prod.snd P contourMarkLaw := measurePreserving_snd
    have hAux : ∀ᵐ w ∂P.map Prod.snd, DenseRange w := by
      rw [hPres.map_eq]
      exact contourMarkLaw_ae_dense_range
    exact ae_of_ae_map hPres.measurable.aemeasurable hAux
  have hLimF : TendstoInDistribution A atTop F (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hA k).aemeasurable) hF.aemeasurable
      (hDense.mono fun w hw => roundedOriginalEmpirical_tendsto n (resetContourRoot w) hw)
  have hLimG : TendstoInDistribution B atTop G (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hB k).aemeasurable) hG.aemeasurable
      (hDense.mono fun w hw => roundedOriginalEmpirical_tendsto n w hw)
  have hEq : (fun k => (⟨P.map (A k),inferInstance⟩ : ProbabilityMeasure CompactGHP)) =
      (fun k => (⟨P.map (B k),inferInstance⟩ : ProbabilityMeasure CompactGHP)) := by
    funext k
    exact Subtype.ext (map_roundedOriginalEmpirical_eq_of_originalMatrix μ hSource n k)
  have hTF := hLimF.tendsto
  change Tendsto (fun k => (⟨P.map (A k),_⟩ : ProbabilityMeasure CompactGHP)) atTop _ at hTF
  rw [hEq] at hTF
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hTF hLimG.tendsto)

end WP.V5.Brownian.MeasuredReroot


namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The natural measured Brownian sphere rerooting law follows from the
published finite marked distance-matrix identity on its original paths. -/
theorem original_measured_brownian_reroot_of_finite_distance_matrices
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (hSource : OriginalFiniteRerootMatrices μ) :
    μ.map (fun w => measuredUnitSphereAt w 0) =
      (μ.prod (volume : Measure I)).map (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) :=
  measured_brownian_reroot_of_original_finite_mark_laws μ
    (original_empirical_reroot_of_finite_distance_matrices μ hSource)

end WP.V5.Brownian.MeasuredReroot
