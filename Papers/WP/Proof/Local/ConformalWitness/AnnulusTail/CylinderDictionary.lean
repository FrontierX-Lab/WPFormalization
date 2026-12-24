import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry
import Mathlib.Geometry.Manifold.HasGroupoid

/-! OWN open-interior/frontier dictionary for a genuine closed cylinder in
an actual plane-charted surface. No desired end/atlas field is assumed. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.AnnulusTail

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.V5.Stage1.CollarInjectivity

/-- Actual positive-height cylinder images are open, by the existing ordinary
planar invariance input applied to the real cylinder and target charts. -/
theorem closedCylinder_positive_open {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ × ℝ) X]
    (m : C(LoopCircle × Ici (0 : ℝ), X)) (hm : Function.Injective m) :
    IsOpen (m '' {p : LoopCircle × Ici (0 : ℝ) | 0 < p.2.val}) := by
  let : ChartedSpace ℝ LoopCircle := loopCircleCharts
  let : ChartedSpace ℝ (Ioi (0 : ℝ)) := isOpen_Ioi.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × Ioi (0 : ℝ)) :=
    prodChartedSpace ℝ LoopCircle ℝ (Ioi (0 : ℝ))
  let j : LoopCircle × Ioi (0 : ℝ) → LoopCircle × Ici (0 : ℝ) :=
    fun p => (p.1, ⟨p.2.val, by change 0 ≤ p.2.val; exact p.2.property.le⟩)
  have hj : Continuous j := by fun_prop
  have hji : Function.Injective j := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun a : LoopCircle × Ici (0 : ℝ) => a.1) h
    · exact Subtype.ext (congrArg (fun a => a.2.val) h)
  have ho := charted_isOpenMap (m ∘ j) (m.continuous.comp hj) (hm.comp hji)
  have he : range (m ∘ j) = m '' {p : LoopCircle × Ici (0 : ℝ) | 0 < p.2.val} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨j p, p.2.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2.val, hp⟩), rfl⟩
  exact he ▸ ho.isOpen_range

/-- A zero-height point of a genuine closed cylinder cannot become an interior
point in the surface: the inverse on any open image would give an open planar
map into a closed half-cylinder containing a boundary point. -/
theorem closedCylinder_zero_not_interior {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ × ℝ) X]
    (m : C(LoopCircle × Ici (0 : ℝ), X)) (hm : IsClosedEmbedding m) (z : LoopCircle) :
    m (z, ⟨0, by simp⟩) ∉ interior (range m) := by
  let : ChartedSpace (ℝ × ℝ) (LoopCircle × ℝ) := annulusCharts
  let U : TopologicalSpace.Opens X := ⟨interior (range m), isOpen_interior⟩
  let E := hm.isEmbedding.toHomeomorph
  let f : U → LoopCircle × ℝ := fun x =>
    let p := E.symm ⟨x.val, interior_subset x.property⟩
    (p.1, p.2.val)
  have hf : Continuous f := by
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) |>.comp
      (E.symm.continuous.comp ((continuous_subtype_val.subtype_mk
        (fun x : U => interior_subset x.property))))
  have hfi : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    have hh : E.symm ⟨x.val, interior_subset x.property⟩ =
        E.symm ⟨y.val, interior_subset y.property⟩ := by
      apply Prod.ext
      · exact congrArg (fun a : LoopCircle × ℝ => a.1) h
      · apply Subtype.ext
        exact congrArg Prod.snd h
    apply Subtype.ext
    exact congrArg (fun a : range m => a.val) (E.symm.injective hh)
  have ho : IsOpen (range f) := (charted_isOpenMap f hf hfi).isOpen_range
  intro hz
  let x : U := ⟨m (z, ⟨0, by simp⟩), hz⟩
  have hx : f x = (z, 0) := by
    change ( (E.symm (E (z, ⟨0, by simp⟩))).1,
      (E.symm (E (z, ⟨0, by simp⟩))).2.val) = _
    rw [E.symm_apply_apply]
  let V : Set ℝ := (fun r : ℝ => (z, r)) ⁻¹' range f
  have hV : IsOpen V := ho.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ V := ⟨x, hx⟩
  have hsub : V ⊆ Ici (0 : ℝ) := by
    rintro r ⟨y, hy⟩
    have hh := congrArg Prod.snd hy
    change (E.symm ⟨y.val, interior_subset y.property⟩).2.val = r at hh
    change 0 ≤ r
    rw [← hh]
    exact (E.symm ⟨y.val, interior_subset y.property⟩).2.property
  have hi := interior_maximal hsub hV h0
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hi

/-- The WHOLE frontier is exactly the original zero circle. -/
theorem closedCylinder_frontier {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ × ℝ) X]
    (m : C(LoopCircle × Ici (0 : ℝ), X)) (hm : IsClosedEmbedding m) :
    frontier (range m) = range (fun z : LoopCircle => m (z, ⟨0, by simp⟩)) := by
  rw [hm.isClosed_range.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    have hz : p.2.val = 0 := by
      by_contra hne
      have hpos : 0 < p.2.val := lt_of_le_of_ne p.2.property (Ne.symm hne)
      have ho := closedCylinder_positive_open m hm.injective
      exact hp (interior_maximal (image_subset_range _ _) ho ⟨p, hpos, rfl⟩)
    exact ⟨p.1, congrArg m (Prod.ext rfl (Subtype.ext hz.symm))⟩
  · rintro ⟨z, rfl⟩
    exact ⟨mem_range_self _, closedCylinder_zero_not_interior m hm z⟩

/-- All normal CuspEndBoundedBy fields from a REAL closed embedding and its
literal original zero-section graph; no end property is supplied as a field. -/
def cuspEnd_of_closedCylinder {X : Type*} [MetricSpace X]
    [ChartedSpace (ℝ × ℝ) X] (f : ClosedLoop X)
    (m : C(LoopCircle × Ici (0 : ℝ), X)) (hm : IsClosedEmbedding m)
    (hzero : ∀ z, m (z, ⟨0, by simp⟩) = f.circleMap z) : CuspEndBoundedBy f where
  map := m
  closedEmbedding := hm
  boundary := hzero
  inner_open := closedCylinder_positive_open m hm.injective
  frontier_eq := by
    rw [closedCylinder_frontier m hm]
    have he : (fun z => m (z, ⟨0, by simp⟩)) = f.circleMap := funext hzero
    rw [he]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      induction z using Quot.ind with
      | _ t => exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Quot.mk loopCircleEndpoint t, rfl⟩

end WP.V5.Local.ConformalWitness.AnnulusTail
