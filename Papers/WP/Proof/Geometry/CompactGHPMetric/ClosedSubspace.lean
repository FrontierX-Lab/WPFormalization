import Papers.WP.Proof.Geometry.CompactFiniteApproximation

/-! Measured compact subspaces of one physical ambient compact space.
The mass is the actual restriction and the root remains the same point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry

/-- The closed subspace with its induced metric and actual restriction. -/
def measuredCompactSubspace (X : CompactPointedMeasured) (K : Set X)
    (hK : IsClosed K) (hRoot : X.root ∈ K) : CompactPointedMeasured where
  Carrier := K
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨X.root,hRoot⟩
  measure := X.measure.comap Subtype.val
  compact := isCompact_iff_compactSpace.mp hK.isCompact
  finite := by
    constructor
    rw [comap_subtype_coe_apply hK.measurableSet,image_univ,Subtype.range_coe]
    exact measure_lt_top _ _

/-- A compact closed subspace is close in compact GHP when it is close
in the ambient metric and carries all but a small amount of the area. -/
theorem compactGHP_measuredCompactSubspace_le (X : CompactPointedMeasured) (K : Set X)
    (hK : IsClosed K) (hRoot : X.root ∈ K) {ε : ℝ} (hε : 0 < ε)
    (hNear : ∀ x : X, ∃ y : K, dist x y.val < ε/2)
    (hMass : X.measure Kᶜ ≤ ENNReal.ofReal ε) :
    compactGHP X.toPointedMeasured (measuredCompactSubspace X K hK hRoot).toPointedMeasured ≤
      5*ε := by
  classical
  let Y := measuredCompactSubspace X K hK hRoot
  change compactGHP X.toPointedMeasured Y.toPointedMeasured ≤ _
  obtain ⟨n,c,assign,_,hAssign,hc⟩ := exists_borel_finite_net X.root (half_pos hε)
  choose a ha using fun i : Fin (n+1) => hNear (c i)
  let f (x : X) : K := if hx : x ∈ K then ⟨x,hx⟩ else a (assign x)
  have hSet (s : Set K) :
      f ⁻¹' s = (Subtype.val '' s) ∪ (Kᶜ ∩ (a ∘ assign) ⁻¹' s) := by
    ext x
    change (if hx : x ∈ K then ⟨x,hx⟩ else a (assign x)) ∈ s ↔ _
    by_cases hx : x ∈ K
    · rw [dite_eq_left hx]
      constructor
      · intro hxS
        exact Or.inl ⟨⟨x,hx⟩,hxS,rfl⟩
      · rintro (⟨y,hy,rfl⟩ | ⟨hn,_⟩)
        · exact hy
        · exact (hn hx).elim
    · rw [dite_eq_right hx]
      constructor
      · intro h
        exact Or.inr ⟨hx,h⟩
      · rintro (⟨y,_,rfl⟩ | ⟨_,h⟩)
        · exact (hx y.property).elim
        · exact h
  have hMeas : Measurable f := by
    intro s hs
    rw [hSet]
    exact ((MeasurableEmbedding.subtype_coe hK.measurableSet).measurableSet_image.mpr hs).union
      (hK.measurableSet.compl.inter (((measurable_of_countable a).comp hAssign) hs))
  refine compactGHP_le_of_label_approximation X Y X.measure id f Subtype.val id ⟨X.root,hRoot⟩
    hε rfl rfl (fun i j => ?_) Function.surjective_id Function.surjective_id ?_
    measurable_id hMeas Measure.map_id ?_
  · change |dist i.val j.val - dist i.val j.val| ≤ 2*ε
    rw [sub_self,abs_zero]
    positivity
  · intro x
    change dist x (f x).val ≤ ε
    unfold f
    by_cases hx : x ∈ K
    · rw [dite_eq_left hx,dist_self]
      exact hε.le
    · rw [dite_eq_right hx]
      exact (dist_triangle x (c (assign x)) (a (assign x)).val).trans (by linarith [hc x, ha (assign x)])
  · intro s hs
    change Set K at s
    change (X.measure.comap (Subtype.val : K → X)) s ≤ (X.measure.map f) s ∧
      (X.measure.map f) s ≤ (X.measure.comap (Subtype.val : K → X)) s + ENNReal.ofReal ε
    rw [Measure.map_apply hMeas hs,comap_subtype_coe_apply hK.measurableSet,hSet s]
    constructor
    · exact measure_mono subset_union_left
    · exact (measure_union_le _ _).trans (add_le_add le_rfl ((measure_mono inter_subset_left).trans hMass))

end WP.V5.MeasuredGeometry
