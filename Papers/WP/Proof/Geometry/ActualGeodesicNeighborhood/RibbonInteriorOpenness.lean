import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonCollapse
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCyclesConcrete

/-! Positively thickened ribbon interiors are open away from the literal
spine, using the actual boundary cycles and the original quotient charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.V5.Stage1.CollarInjectivity

/-- Every continuous ribbon map that is injective on positive levels
has an open image of its positive, strictly interior strip points. -/
theorem actual_ribbon_positive_interior_open {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I,OrbitSurface Γ))
    (hInj : InjOn f {p | 0 < p.2.val}) :
    IsOpen (f '' {p | 0 < p.2.val ∧ p.2.val < 1}) := by
  let A := Ioo (0 : ℝ) 1
  let : Nonempty A := ⟨⟨1 / 2,by change (0 : ℝ) < 1 / 2 ∧ 1 / 2 < 1; norm_num⟩⟩
  let : ChartedSpace ℝ LoopCircle := loopCircleCharts
  let : ChartedSpace ℝ A :=
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × A) := prodChartedSpace ℝ LoopCircle ℝ A
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  let e (c : R.BoundaryCycle N) := cycleCircleHomeomorph N R WP.Topology.FiniteCyclicInterval.classics c
  let r (t : A) : I := ⟨t.val,t.property.1.le,t.property.2.le⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  let F (c : R.BoundaryCycle N) (p : LoopCircle × A) : OrbitSurface Γ :=
    f ((e c p.1).val,r p.2)
  have hF (c : R.BoundaryCycle N) : Continuous (F c) := f.continuous.comp
    ((continuous_subtype_val.comp ((e c).continuous.comp continuous_fst)).prodMk
      (hr.comp continuous_snd))
  have hi (c : R.BoundaryCycle N) : Injective (F c) := by
    intro p q h
    have he := hInj (show 0 < (r p.2).val from p.2.property.1)
      (show 0 < (r q.2).val from q.2.property.1) h
    exact Prod.ext ((e c).injective (Subtype.ext (congrArg Prod.fst he)))
      (Subtype.ext (congrArg (fun p : BoundaryWalkSpace N R × I => p.2.val) he))
  have hO (c : R.BoundaryCycle N) : IsOpen (range (F c)) := by
    simpa only [image_univ] using charted_isOpenMap (F c) (hF c) (hi c) univ isOpen_univ
  have hRange : f '' {p | 0 < p.2.val ∧ p.2.val < 1} = ⋃ c, range (F c) := by
    ext x
    constructor
    · rintro ⟨⟨p,t⟩,ht,rfl⟩
      let c := boundaryWalkCycle N R p
      obtain ⟨u,hu⟩ := (e c).surjective ⟨p,rfl⟩
      exact mem_iUnion.mpr ⟨c,⟨(u,⟨t.val,ht⟩),congrArg f (Prod.ext (congrArg Subtype.val hu) rfl)⟩⟩
    · intro hx
      obtain ⟨c,⟨⟨s,t⟩,rfl⟩⟩ := mem_iUnion.mp hx
      exact ⟨((e c s).val,r t),t.property,rfl⟩
  rw [hRange]
  exact isOpen_iUnion hO

/-- To show the original whole ribbon interior is open, only ambient
neighborhood coverage at the actual spine must be proved. -/
theorem actual_ribbon_interior_open_of_spine_neighborhoods {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I,OrbitSurface Γ))
    (hZero : ∀ p, f (p,0) = boundaryWalk N R p)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hSpine : N.support ⊆ interior (f '' {p | p.2.val < 1})) :
    IsOpen (f '' {p | p.2.val < 1}) := by
  have hO := actual_ribbon_positive_interior_open N R f hInj
  let V := f '' {p | p.2.val < 1}
  have hSub : V ⊆ interior V := by
    rintro _ ⟨⟨p,t⟩,ht,rfl⟩
    by_cases h : 0 < t.val
    · exact interior_maximal (image_mono (fun _ h' => h'.2)) hO ⟨(p,t),⟨h,ht⟩,rfl⟩
    · have he : t = 0 := Subtype.ext (le_antisymm (not_lt.mp h) t.property.1)
      rw [he,hZero]
      exact hSpine (boundaryWalk_mem_support N R p)
  exact isOpen_iff_mem_nhds.mpr fun p hp => mem_interior_iff_mem_nhds.mp (hSub hp)

end WP.V5.Stage1.GeodesicNeighborhood
