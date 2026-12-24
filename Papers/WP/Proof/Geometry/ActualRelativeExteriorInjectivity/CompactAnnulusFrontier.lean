import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry

namespace WP.V5.Stage1.CollarInjectivity

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Inner points of an actual embedded compact annulus occupy an open
subset of the orbit surface. Its frontier lies on the original boundaries. -/
theorem compact_annulus_frontier
    (f g : ClosedLoop (OrbitSurface Γ)) (A : AnnulusBetween f g) :
    (interior (range A.map)).Nonempty ∧ frontier (range A.map) ⊆ f.trace ∪ g.trace := by
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  let : ChartedSpace ℝ LoopCircle := loopCircleCharts
  let J := Ioo (0 : ℝ) 1
  let : Nonempty J := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  let : ChartedSpace ℝ J := isOpen_Ioo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × J) := prodChartedSpace ℝ LoopCircle ℝ J
  let j (p : LoopCircle × J) : LoopCircle × unitInterval :=
    (p.1, ⟨p.2.val, ⟨p.2.property.1.le, p.2.property.2.le⟩⟩)
  have hj : Continuous j := by fun_prop
  have hi : Function.Injective j := by
    intro a b h
    exact Prod.ext (congrArg (fun p : LoopCircle × unitInterval => p.1) h)
      (Subtype.ext (congrArg (fun p : LoopCircle × unitInterval => p.2.val) h))
  let F := A.map ∘ j
  have hOpen : IsOpen (range F) :=
    (charted_isOpenMap F (A.map.continuous.comp hj) (A.injective.comp hi)).isOpen_range
  have hSub : range F ⊆ interior (range A.map) := interior_maximal (range_comp_subset_range _ _) hOpen
  let p : LoopCircle × J := (Quot.mk loopCircleEndpoint 0, ⟨1 / 2, by constructor <;> norm_num⟩)
  refine ⟨⟨F p, hSub (mem_range_self _)⟩, ?_⟩
  have hClosed := (isCompact_range A.map.continuous).isClosed
  intro y hy
  rw [hClosed.frontier_eq] at hy
  obtain ⟨⟨z, t⟩, rfl⟩ := hy.1
  have hEnds : t = 0 ∨ t = 1 := by
    by_contra! hne
    let s : J := ⟨t.val, lt_of_le_of_ne t.property.1 (fun h => hne.1 (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h => hne.2 (Subtype.ext h))⟩
    exact hy.2 (hSub ⟨(z, s), rfl⟩)
  rcases hEnds with rfl | rfl
  · rw [A.boundary_zero]
    left
    induction z using Quot.ind with
    | _ t => exact ⟨t, rfl⟩
  · rw [A.boundary_one]
    right
    generalize A.endReparam z = w
    induction w using Quot.ind with
    | _ t => exact ⟨t, rfl⟩

end WP.V5.Stage1.CollarInjectivity
