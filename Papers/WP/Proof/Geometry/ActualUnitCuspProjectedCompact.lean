import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedWindow

/-! Compactness of the original projected window. A small global
depth forces proximity to the exact retained window uniformly on the
old compact ball, even at a non-length boundary of that window. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.V5.MeasuredGeometry

/-- Inside a compact old ball, the anchors whose distance to the
closed core is sufficiently small approach the exact retained set
with the marked root adjoined. This does not require inward density
of the ball boundary. -/
theorem projected_window_near_core_in_old_ball {X : Type*} [MetricSpace X] [ProperSpace X]
    (o : X) (R : ℝ) (C : Set X) (hC : IsClosed C) (hne : C.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ closedBall o R, infDist x C < η →
      infDist x (closedBall o R ∩ (C ∪ {o})) < ε := by
  let K := closedBall o R ∩ (C ∪ {o})
  let D := closedBall o R ∩ {x | ε ≤ infDist x K}
  have hD : IsCompact D := (isCompact_closedBall o R).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt K))
  by_cases hDN : D.Nonempty
  · obtain ⟨y,hy,hMin⟩ := hD.exists_isMinOn hDN (continuous_infDist_pt C).continuousOn
    have hPos : 0 < infDist y C := by
      apply lt_of_le_of_ne infDist_nonneg
      intro he
      have hY : y ∈ C := (hC.mem_iff_infDist_zero hne).mpr he.symm
      have hYK : y ∈ K := ⟨hy.1,Or.inl hY⟩
      exact hε.not_ge ((infDist_zero_of_mem hYK) ▸ hy.2)
    refine ⟨infDist y C,hPos,fun x hx hDepth => ?_⟩
    apply lt_of_not_ge
    intro hxFar
    exact hDepth.not_ge (hMin ⟨hx,hxFar⟩)
  · refine ⟨1,by norm_num,fun x hx _ => ?_⟩
    exact lt_of_not_ge (fun h => hDN ⟨x,hx,h⟩)

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The physical projected window is compact with finite projected
mass, including the isolated-root case. -/
def compactProjectedUnitWindow (T : OrbitSurface Γ → OrbitSurface Γ)
    (hC : IsClosed (range T))
    (hMass : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T))
    (o : OrbitSurface Γ) (R : ℝ≥0) : CompactPointedMeasured where
  toPointedMeasured := projectedUnitWindow Γ T o R
  compact := by
    change CompactSpace (closedBall o (R : ℝ) ∩ (range T ∪ {o}) : Set (OrbitSurface Γ))
    exact isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).inter_right (hC.union isClosed_singleton))
  finite := by
    let _ : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T) := hMass
    let K := closedBall o (R : ℝ) ∩ (range T ∪ {o})
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (hC.union isClosed_singleton)
    constructor
    change (((OrbitSurface.area Γ).map T).comap (Subtype.val : K → OrbitSurface Γ)) univ < ⊤
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet,image_univ,Subtype.range_coe]
    exact hK.measure_lt_top

end WP.V5.Spectral.ActualFilledNormal
