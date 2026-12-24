import Papers.WP.Proof.Topology.CanonicalOrientableSingularEuler

/-! A genuine swapped bigon: two distinct corners, one boundary edge, one whole disk. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.TrueSphereEuler

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.PartialMatchingClassification
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open Set Metric _root_.Topology

def bigonMatching : FiniteSideMatching 2 where
  mate := Equiv.swap 0 1
  involutive := Equiv.swap_apply_self 0 1

abbrev Bigon := Quot bigonMatching.relation

theorem bigon_mate_ne (i : Fin 2) : bigonMatching.mate i ≠ i := by
  fin_cases i <;> decide

theorem bigon_rotate_mate (i : Fin 2) : finRotate 2 (bigonMatching.mate i) = i := by
  fin_cases i <;> decide

theorem bigon_corner_iff (i j : Fin 2) : VEquiv bigonMatching i j ↔ i = j := by
  constructor
  · intro h
    induction h with
    | rel i j h => exact (h.2.trans (bigon_rotate_mate i)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact hi.trans hj
  · rintro rfl
    exact Relation.EqvGen.refl _

instance bigonT2 : T2Space Bigon := quotient_t2 bigonMatching (by decide)

def vertex (i : Fin 2) : Bigon := Quot.mk _ (bigonMatching.arc i 0)
def arc (_e : Unit) (t : unitInterval) : Bigon := Quot.mk _ (bigonMatching.arc 0 t)
def skeleton : Set Bigon := Quot.mk bigonMatching.relation ''
  {z : Complex.ClosedUnitDisc | ‖z.val‖ = 1}

theorem vertex_injective : Function.Injective vertex := by
  intro i j he
  exact (bigon_corner_iff i j).mp
    ((eqvGen_vertices_iff bigonMatching (by decide) i j).mp (Quot.eqvGen_exact he))

theorem arc_start : arc () 0 = vertex 0 := rfl

theorem arc_finish : arc () 1 = vertex 1 := by
  unfold arc vertex
  rw [arc_join, show finRotate 2 (0 : Fin 2) = 1 from by decide]

theorem arc_continuous (e : Unit) : Continuous (arc e) :=
  continuous_quot_mk.comp (continuous_arc bigonMatching 0)

private theorem disk_arc_interior {i j : Fin 2} {s t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : bigonMatching.arc i s = bigonMatching.arc j t) : i = j ∧ s = t := by
  rcases (arc_eq_iff bigonMatching (by decide) i j s t).mp he with h | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
  · exact h
  · subst t
    norm_num at ht0
  · subst t
    norm_num at ht1

private theorem disk_arc_not_vertex (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ¬IsVertex bigonMatching (bigonMatching.arc 0 t) := by
  rintro ⟨v, he⟩
  rcases (vertex_arc_iff bigonMatching (by decide) v 0 t).mp he.symm with ⟨ht, _⟩ | ⟨ht, _⟩
  · subst t
    norm_num at ht0
  · subst t
    norm_num at ht1

theorem arc_avoids_vertices (e : Unit) (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) : arc e t ∉ Set.range vertex := by
  rintro ⟨i, hi⟩
  have hq : Relation.EqvGen bigonMatching.relation
      (bigonMatching.arc i 0) (bigonMatching.arc 0 t) := Quot.eqvGen_exact hi
  rcases (eqvGen_iff_normal bigonMatching (by decide) _ _).mp hq with he | hr | hc
  · exact disk_arc_not_vertex t ht0 ht1 ⟨i, he.symm⟩
  · obtain ⟨_, j, _, _, hj⟩ := relation_at_vertex bigonMatching (by decide) hr ⟨i, rfl⟩
    exact disk_arc_not_vertex t ht0 ht1 ⟨j, hj⟩
  · obtain ⟨_, j, _, _, hj⟩ := hc
    exact disk_arc_not_vertex t ht0 ht1 ⟨j, hj⟩

theorem arc_fibers (e f : Unit) (s t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (he : arc e s = arc f t) :
    e = f ∧ s = t := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  rcases (eqvGen_iff_normal bigonMatching (by decide) _ _).mp (Quot.eqvGen_exact he)
    with hh | hr | hc
  · exact (disk_arc_interior ht0 ht1 hh).2
  · obtain ⟨i, hi, u, hx, hy⟩ := hr
    have h := disk_arc_interior ht0 ht1 hy.symm
    have hu0 : 0 < (u : ℝ) := by
      have he' := congrArg Subtype.val h.2
      simp only [unitInterval.coe_symm_eq] at he'
      linarith
    have hu1 : (u : ℝ) < 1 := by
      have he' := congrArg Subtype.val h.2
      simp only [unitInterval.coe_symm_eq] at he'
      linarith
    have h' := disk_arc_interior hu0 hu1 hx
    exact False.elim (bigon_mate_ne 0 ((congrArg bigonMatching.mate h'.1).trans h.1))
  · obtain ⟨_, j, _, _, hj⟩ := hc
    exact False.elim (disk_arc_not_vertex t ht0 ht1 ⟨j, hj⟩)

theorem bigon_boundary_cover (x : Complex.ClosedUnitDisc) (hx : ‖x.val‖ = 1) :
    ∃ i : Fin 2, ∃ t : unitInterval, bigonMatching.arc i t = x := by
  let z := (PolygonCell.closedUnitDiscHomeomorph 2).symm x
  obtain ⟨i, t, he⟩ := PolygonCell.exists_side_eq_of_mem_sphere (by decide) z
    (mem_sphere_zero_iff_norm.mpr hx)
  refine ⟨i, t, ?_⟩
  have hh := congrArg (PolygonCell.closedUnitDiscHomeomorph 2) he
  dsimp only [z] at hh
  rw [PolygonCell.closedUnitDiscHomeomorph_side, Homeomorph.apply_symm_apply] at hh
  exact hh

theorem projected_arc (i : Fin 2) (t : unitInterval) :
    ∃ s : unitInterval, arc () s = Quot.mk _ (bigonMatching.arc i t) := by
  fin_cases i
  · exact ⟨t, rfl⟩
  · refine ⟨unitInterval.symm t, Quot.sound ?_⟩
    refine ⟨0, bigon_mate_ne 0, unitInterval.symm t, rfl, ?_⟩
    rw [unitInterval.symm_symm]
    rfl

theorem graph_cover : Set.range vertex ∪ ⋃ e, Set.range (arc e) = skeleton := by
  apply Set.Subset.antisymm
  · rintro q (⟨i, rfl⟩ | hq)
    · exact ⟨_, CanonicalOrientableEuler.disk_arc_norm _ _ _, rfl⟩
    · obtain ⟨_e, t, rfl⟩ := Set.mem_iUnion.mp hq
      exact ⟨_, CanonicalOrientableEuler.disk_arc_norm _ _ _, rfl⟩
  · rintro q ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := bigon_boundary_cover x hx
    obtain ⟨s, hs⟩ := projected_arc i t
    exact Or.inr (Set.mem_iUnion.mpr ⟨(), s, hs⟩)

def graphData : RationalNativeGraph.Data Bigon (Fin 2) Unit where
  carrier := skeleton
  vertex := vertex
  arc := arc
  vertex_injective := vertex_injective
  arc_continuous := arc_continuous
  endpoints _e := ⟨⟨0, rfl⟩, ⟨1, arc_finish.symm⟩⟩
  fibers := arc_fibers
  avoids := arc_avoids_vertices
  cover := graph_cover

abbrev Plane := Fin 2 → ℝ
abbrev PiDisk := closedBall (0 : Plane) 1

/-- Exactly the same original whole disk point, after the proved norm-disk coordinate change. -/
def characteristic (x : Plane) : Bigon := by
  classical
  exact if hx : x ∈ closedBall (0 : Plane) 1 then
    Quot.mk _ (CanonicalOrientableEuler.diskHomeomorph ⟨x, hx⟩)
    else Quot.mk _ (⟨0, by simp⟩ : Complex.ClosedUnitDisc)

theorem characteristic_closed (x : Plane) (hx : x ∈ closedBall (0 : Plane) 1) :
    characteristic x = Quot.mk bigonMatching.relation
      (CanonicalOrientableEuler.diskHomeomorph ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

theorem quotient_interior_injective (x y : Complex.ClosedUnitDisc) (hx : ‖x.val‖ < 1)
    (he : Quot.mk bigonMatching.relation x = Quot.mk _ y) : x = y := by
  rcases (eqvGen_iff_normal bigonMatching (by decide) x y).mp (Quot.eqvGen_exact he)
    with h | hr | hc
  · exact h
  · obtain ⟨i, _, t, rfl, _⟩ := hr
    rw [CanonicalOrientableEuler.disk_arc_norm] at hx
    exact False.elim (lt_irrefl _ hx)
  · obtain ⟨i, _, _, rfl, _⟩ := hc
    rw [CanonicalOrientableEuler.disk_arc_norm] at hx
    exact False.elim (lt_irrefl _ hx)

theorem quotient_mem_skeleton (x : Complex.ClosedUnitDisc) :
    Quot.mk bigonMatching.relation x ∈ skeleton ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨z, hz, he⟩
    by_contra hn
    have hx : ‖x.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property) hn
    exact hn (quotient_interior_injective x z hx he.symm ▸ hz)
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem characteristic_continuous : ContinuousOn characteristic (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun x : PiDisk => characteristic x.val) = fun x : PiDisk =>
      Quot.mk bigonMatching.relation (CanonicalOrientableEuler.diskHomeomorph x) := by
    funext x
    exact characteristic_closed x.val x.property
  change Continuous (fun x : PiDisk => characteristic x.val)
  rw [he]
  exact continuous_quot_mk.comp CanonicalOrientableEuler.diskHomeomorph.continuous

theorem characteristic_interior_bijective : BijOn characteristic (ball 0 1) skeletonᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [characteristic_closed x (ball_subset_closedBall hx)]
    change ¬Quot.mk _ (CanonicalOrientableEuler.diskHomeomorph
      ⟨x, ball_subset_closedBall hx⟩) ∈ skeleton
    rw [quotient_mem_skeleton]
    exact ne_of_lt (mem_ball_zero_iff.mp
      ((CanonicalOrientableEuler.diskHomeomorph_ball ⟨x, ball_subset_closedBall hx⟩).mpr hx))
  · intro x hx y hy he
    rw [characteristic_closed x (ball_subset_closedBall hx),
      characteristic_closed y (ball_subset_closedBall hy)] at he
    have hz := (CanonicalOrientableEuler.diskHomeomorph_ball
      ⟨x, ball_subset_closedBall hx⟩).mpr hx
    have hh := quotient_interior_injective _ _ (mem_ball_zero_iff.mp hz) he
    exact congrArg Subtype.val (CanonicalOrientableEuler.diskHomeomorph.injective hh)
  · intro q hq
    induction q using Quot.ind with
    | _ z =>
      have hz : ‖z.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property)
        (fun he => hq ((quotient_mem_skeleton z).mpr he))
      let x := CanonicalOrientableEuler.diskHomeomorph.symm z
      have hx : x.val ∈ ball 0 1 :=
        (CanonicalOrientableEuler.diskHomeomorph_ball x).mp (by
          simpa only [x, Homeomorph.apply_symm_apply] using mem_ball_zero_iff.mpr hz)
      refine ⟨x.val, hx, ?_⟩
      rw [characteristic_closed x.val x.property]
      exact congrArg (Quot.mk bigonMatching.relation)
        (CanonicalOrientableEuler.diskHomeomorph.apply_symm_apply z)

theorem characteristic_boundary : MapsTo characteristic (sphere 0 1) skeleton := by
  intro x hx
  rw [characteristic_closed x (sphere_subset_closedBall hx), quotient_mem_skeleton]
  exact mem_sphere_zero_iff_norm.mp
    ((CanonicalOrientableEuler.diskHomeomorph_sphere ⟨x, sphere_subset_closedBall hx⟩).mpr hx)

theorem characteristic_covers : characteristic '' closedBall 0 1 = univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quot.ind with
  | _ z =>
      refine ⟨(CanonicalOrientableEuler.diskHomeomorph.symm z).val,
        (CanonicalOrientableEuler.diskHomeomorph.symm z).property, ?_⟩
      rw [characteristic_closed _ (CanonicalOrientableEuler.diskHomeomorph.symm z).property]
      exact congrArg (Quot.mk bigonMatching.relation)
        (CanonicalOrientableEuler.diskHomeomorph.apply_symm_apply z)

def attachment : RationalSingleDisk.Attachment Bigon graphData.carrier where
  characteristic := characteristic
  continuous := characteristic_continuous
  interior_bijective := characteristic_interior_bijective
  boundary_maps := characteristic_boundary
  covers := characteristic_covers

local instance vertexTopology : TopologicalSpace (Fin 2) := ⊥
local instance vertexDiscrete : DiscreteTopology (Fin 2) := ⟨rfl⟩
local instance edgeTopology : TopologicalSpace Unit := ⊥
local instance edgeDiscrete : DiscreteTopology Unit := ⟨rfl⟩

theorem bigon_homology_finite (n : ℕ) : Module.Finite ℚ (RationalHomology.group Bigon n) :=
  RationalSingleDisk.total_finite graphData attachment n

theorem bigon_homology_higher_zero (n : ℕ) :
    CategoryTheory.Limits.IsZero (RationalHomology.group Bigon (n + 3)) :=
  RationalSingleDisk.total_higher_isZero graphData attachment n

/-- Euler of the actual singular homology of the genuine two-sided disk quotient. -/
theorem bigon_singular_euler :
    (Module.finrank ℚ (RationalHomology.group Bigon 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group Bigon 1) +
      Module.finrank ℚ (RationalHomology.group Bigon 2) = 2 := by
  have he := RationalSingleDisk.euler_counts graphData attachment
  simpa [RationalSingleDisk.singularEuler] using he


/-- The genuine whole-circle graph CW, constructed from this actual bigon Data. -/
@[instance_reducible]
def graphCW : CWComplex skeleton :=
  FiniteNativeGraph.finiteNativeGraphCW graphData.carrier graphData.vertex graphData.arc
    graphData.vertex_injective graphData.arc_continuous graphData.endpoints
    graphData.fibers graphData.avoids graphData.cover

private theorem graph_cells_finite (n : ℕ) : Finite (graphCW.cell n) := by
  rcases n with _ | _ | n
  · change Finite (Fin 2)
    infer_instance
  · change Finite Unit
    infer_instance
  · change Finite PEmpty
    infer_instance

private theorem graph_no_higher (n : ℕ) (hn : 2 ≤ n) : IsEmpty (graphCW.cell n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change IsEmpty PEmpty
  infer_instance

@[instance_reducible]
def absoluteCW : CWComplex (univ : Set Bigon) :=
  SingleTwoCell.extendOneTwoCell skeleton graphCW graph_cells_finite graph_no_higher
    attachment.characteristic attachment.continuous attachment.interior_bijective
    attachment.boundary_maps attachment.covers

theorem absoluteCW_finite : @RelCWComplex.Finite Bigon _ Set.univ ∅
    (@CWComplex.instRelCWComplex _ _ _ absoluteCW) :=
  SingleTwoCell.extendOneTwoCell_finite skeleton graphCW graph_cells_finite graph_no_higher
    attachment.characteristic attachment.continuous attachment.interior_bijective
    attachment.boundary_maps attachment.covers

theorem absoluteCW_card : Nat.card (absoluteCW.cell 0) = 2 ∧
    Nat.card (absoluteCW.cell 1) = 1 ∧ Nat.card (absoluteCW.cell 2) = 1 := by
  have h0 : Nat.card (graphCW.cell 0) = 2 := Nat.card_fin 2
  have h1 : Nat.card (graphCW.cell 1) = 1 := by change Nat.card Unit = 1; simp
  have h2 : Nat.card (graphCW.cell 2) = 0 := by change Nat.card PEmpty = 0; simp
  have he := SingleTwoCell.extendOneTwoCell_card skeleton graphCW graph_cells_finite
    graph_no_higher attachment.characteristic attachment.continuous
    attachment.interior_bijective attachment.boundary_maps attachment.covers
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h0, show (0 : ℕ) ≠ 2 from by decide, ite_false, add_zero] using he 0
  · simpa only [h1, show (1 : ℕ) ≠ 2 from by decide, ite_false, add_zero] using he 1
  · simpa only [h2, ite_true, zero_add] using he 2

theorem absoluteCW_disk_map (x : Plane) :
    absoluteCW.map 2 (Sum.inr ⟨⟨rfl⟩⟩) x = characteristic x := rfl

theorem absoluteCW_native_map (t : unitInterval) :
    absoluteCW.map 1 (Sum.inl ()) ![2 * (t : ℝ) - 1] = arc () t :=
  FiniteNativeGraph.finiteNativeGraphCW_native graphData.carrier graphData.vertex graphData.arc
    graphData.vertex_injective graphData.arc_continuous graphData.endpoints
    graphData.fibers graphData.avoids graphData.cover () t

end WP.Topology.TrueSphereEuler
