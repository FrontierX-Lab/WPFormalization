import Papers.WP.Proof.Geometry.CompactRadialMeasurability.BallComparison
import Mathlib.Topology.MetricSpace.Gluing

/-! A projection to an isometrically retained subset with the same root
gives a rooted GP estimate from its finite bad-transport mass.
Neither area measure is normalized. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry

open Set MeasureTheory Metric

theorem compact_gp_nonneg (X Y : PointedMeasured) : 0≤compactGP X Y := by
  unfold compactGP
  apply Real.sInf_nonneg
  rintro _ ⟨m,_,rfl⟩
  unfold commonAmbientGPCost
  exact add_nonneg dist_nonneg ENNReal.toReal_nonneg

/-- The original clipped target uses the same ambient metric and same root.
A tail bound for the actual projection gives the rooted GP bound without
any compactness or probability normalization. -/
theorem rooted_gp_le_of_finite_projection
    (X Y : PointedMeasured) (f : Y → X) (hf : Isometry f) (hfRoot : f Y.root = X.root)
    (T : X → Y) (hT : Measurable T) (hProj : X.measure.map T = Y.measure)
    (η : ℝ) (hη : 0≤η)
    (hTail : X.measure {x | η < dist x (f (T x))} ≤ ENNReal.ofReal η) :
    compactGP X Y ≤ η := by
  by_contra! h
  let δ := (compactGP X Y - η)/3
  have hδ : 0<δ := div_pos (sub_pos.mpr h) (by norm_num)
  let _ : Nonempty Y := ⟨Y.root⟩
  let m := glueMetricApprox f (id : Y → Y) δ hδ (fun x y => by simp [hf.dist_eq,hδ.le])
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hiX : Isometry (Sum.inl : X → X ⊕ Y) :=
    Isometry.of_dist_eq (fun x y => glueDist.eq_1 f id δ x y)
  have hiY : Isometry (Sum.inr : Y → X ⊕ Y) :=
    Isometry.of_dist_eq (fun x y => glueDist.eq_2 f id δ x y)
  let _ : MeasurableSpace (X ⊕ Y) := RadialClass.originalSumBorel X Y
  let _ : OpensMeasurableSpace (X ⊕ Y) := ⟨by
    unfold borel
    apply MeasurableSpace.generateFrom_le
    intro B hB
    exact RadialClass.originalSumBorel_of_open_preimages X Y B (hB.preimage hiX.continuous)
      (hB.preimage hiY.continuous)⟩
  let l : X → X ⊕ Y := Sum.inl
  let k : X → X ⊕ Y := Sum.inr ∘ T
  have hl : Measurable l := RadialClass.originalSumBorel_inl_measurable X Y
  have hr : Measurable (Sum.inr : Y → X ⊕ Y) := RadialClass.originalSumBorel_inr_measurable X Y
  have hk : Measurable k := hr.comp hT
  have hCross (y : Y) : dist (l (f y)) (Sum.inr y : X ⊕ Y) = δ :=
    glueDist_glued_points f id δ y
  have hNear (x : X) : dist (l x) (k x) ≤ dist x (f (T x)) + δ := by
    calc
      _ ≤ dist (l x) (l (f (T x))) + dist (l (f (T x))) (k x) := dist_triangle _ _ _
      _ = _ := by rw [hiX.dist_eq]; exact congrArg (dist x (f (T x)) + ·) (hCross (T x))
  have hLP : levyProkhorovDist (X.measure.map l) (X.measure.map k) ≤ η+δ := by
    apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hη hδ.le)
    apply levyProkhorovEDist_le_of_forall
    intro ε B hε hεtop hB
    have ht : η+δ < ε.toReal := by
      exact (ENNReal.ofReal_lt_ofReal_iff
        (ENNReal.toReal_pos hε.bot_lt.ne' hεtop.ne)).mp
        (by simpa only [ENNReal.ofReal_toReal hεtop.ne] using hε)
    have hE : ENNReal.ofReal η ≤ ε :=
      (ENNReal.ofReal_le_ofReal (by linarith only [ht,hδ])).trans_eq (ENNReal.ofReal_toReal hεtop.ne)
    have hSm (A B : X → X ⊕ Y) (hA : Measurable A) (hBM : Measurable B)
        (hK : ∀ x, dist (A x) (B x) ≤ dist x (f (T x))+δ)
        (S : Set (X ⊕ Y)) (hS : MeasurableSet S) :
        (X.measure.map A) S ≤ (X.measure.map B) (thickening ε.toReal S) + ε := by
      rw [Measure.map_apply hA hS,Measure.map_apply hBM isOpen_thickening.measurableSet]
      have hSub : A ⁻¹' S ⊆ B ⁻¹' thickening ε.toReal S ∪ {x | η < dist x (f (T x))} := by
        intro x hx
        by_cases hbad : η < dist x (f (T x))
        · exact Or.inr hbad
        · exact Or.inl (mem_thickening_iff.mpr ⟨A x,hx,
            (dist_comm (B x) (A x)).trans_lt
              ((hK x).trans_lt ((add_le_add_left (le_of_not_gt hbad) δ).trans_lt ht))⟩)
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans
        (add_le_add_right (hTail.trans hE) _))
    exact ⟨hSm l k hl hk hNear B hB,
      hSm k l hk hl (fun x => (dist_comm (k x) (l x)).trans_le (hNear x)) B hB⟩
  have hLP' : levyProkhorovDist (X.measure.map Sum.inl) (Y.measure.map Sum.inr) ≤ η+δ := by
    have hm : (X.measure.map k) = Y.measure.map Sum.inr := by
      rw [←Measure.map_map hr hT,hProj]
    rwa [hm] at hLP
  have hCost : compactGP X Y ≤ commonAmbientGPCost X Y m := by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨b,_,rfl⟩
      unfold commonAmbientGPCost
      exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
    · exact ⟨m,⟨hiX,hiY⟩,rfl⟩
  have hBound : commonAmbientGPCost X Y m ≤ δ+(η+δ) := by
    change dist (l X.root) (Sum.inr Y.root) +
      levyProkhorovDist (X.measure.map Sum.inl) (Y.measure.map Sum.inr) ≤ _
    rw [←hfRoot,hCross]
    exact add_le_add_right hLP' δ
  have hFinal := hCost.trans hBound
  dsimp only [δ] at hFinal
  linarith only [h,hFinal]

end WP.V5.MeasuredGeometry
