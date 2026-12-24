import Papers.WP.Proof.Geometry.ActualIncidentCircleLinks
import Papers.WP.Proof.Geometry.ActualVertexCyclePeriods
import Mathlib.GroupTheory.Perm.Cycle.Basic

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicGaussBonnet

theorem exists_small_segment_parameter (q a : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q + t • a ∈ ball q ε := by
  let t := min (1/2 : ℝ) (ε / (2 * (‖a‖ + 1)))
  have hd : 0 < 2 * (‖a‖ + 1) := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hd)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have he : t * (‖a‖ + 1) ≤ ε / 2 := by
    have hh := (le_div_iff₀ hd).mp (min_le_right (1/2 : ℝ) (ε / (2*(‖a‖+1))))
    nlinarith
  refine ⟨t, ht, ht1, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

/-- The original rational action preserves genuine open chords as well as their closed
segments; injectivity prevents either ideal or finite endpoint from being acquired. -/
theorem kleinAction_mem_openSegment (g : GL (Fin 2) ℝ) (a b x : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) :
    kleinAction g x ∈ openSegment ℝ (kleinAction g a) (kleinAction g b) := by
  have hseg : kleinAction g x ∈ segment ℝ (kleinAction g a) (kleinAction g b) := by
    rw [← kleinAction_image_segment_closed g a b ha hb]
    exact ⟨x, openSegment_subset_segment ℝ _ _ hx, rfl⟩
  have hxn : x ∈ closedBall (0 : ℂ) 1 :=
    (convex_closedBall (0 : ℂ) 1).segment_subset (by simpa using ha) (by simpa using hb)
      (openSegment_subset_segment ℝ _ _ hx)
  apply mem_openSegment_of_ne_left_right ?_ ?_ hseg
  · intro he
    have he' := kleinAction_injOn_closedDisk g (by simpa using ha) hxn he
    rw [← he'] at hx
    exact hab (left_mem_openSegment_iff.mp hx)
  · intro he
    have he' := kleinAction_injOn_closedDisk g (by simpa using hb) hxn he
    rw [← he'] at hx
    exact hab (right_mem_openSegment_iff.mp hx)

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- A common genuine neighbor chord forces the actual relative tile element to equal
the unique original side label. All auxiliary chord premises are discharged below for
the two actual neighboring endpoints; no pairing table or contact uniqueness is an input. -/
theorem incident_neighbor_chord_forces_label (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) (hne : γ ≠ δ)
    (i : Fin (dirichletVertices Γ o F).card) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (hab : orderedDirichletVertex Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) ≠ b)
    (hseg : openSegment ℝ
        (orderedDirichletVertex Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ)) b ⊆
      openSegment ℝ (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
    (hdir : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))) b - klein z ∈
      incidentChartCone Γ hf o F hD z hz hv δ) :
    (γ : Γ)⁻¹ * (δ : Γ) = actualEdgeLabel Γ hf o F hD i := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hj : klein ((γ : Γ)⁻¹ • z) = p j := incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  have hpn : ‖p j‖ ≤ 1 := by rw [← hj]; exact (klein_norm_lt_one _).le
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hj, kleinAction_klein]
    change klein ((γ : Γ) • ((γ : Γ)⁻¹ • z)) = klein z
    rw [smul_inv_smul]
  obtain ⟨ε, hε, hdisk, _, hgerm, _⟩ :=
    exists_incident_common_chart_radius Γ hf o F hD z hz hv
  obtain ⟨t, ht, ht1, hxball⟩ := exists_small_segment_parameter (klein z)
    (kleinAction g b - klein z) ε hε
  let x := klein z + t • (kleinAction g b - klein z)
  have hxn : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hdisk hxball
  let w : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxn⟩
  have hw : klein w = x := klein_inverseKlein x hxn
  have hxseg : x ∈ openSegment ℝ (klein z) (kleinAction g b) := by
    refine ⟨1-t, t, by linarith, ht, by ring, ?_⟩
    dsimp only [x]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hneq : kleinAction g (p j) ≠ kleinAction g b :=
    fun he => hab (kleinAction_injOn_closedDisk g (by simpa using hpn) (by simpa using hb) he)
  have hgb : ‖kleinAction g b‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk g (by simpa using hb)
    simpa using hh
  have hback : klein ((γ : Γ)⁻¹ • w) ∈ openSegment ℝ (p j) b := by
    have hh := kleinAction_mem_openSegment g⁻¹ (kleinAction g (p j)) (kleinAction g b) x
      (by rw [hbase]; exact (klein_norm_lt_one z).le) hgb hneq (by rwa [hbase])
    rw [kleinAction_inv_closedDisk g (by simpa using hpn),
      kleinAction_inv_closedDisk g (by simpa using hb)] at hh
    rw [← hw, ← map_inv, kleinAction_klein] at hh
    exact hh
  have hactualedge := hseg hback
  have hPF : klein ((γ : Γ)⁻¹ • w) ∈ fullKleinPolyhedron Γ o F :=
    (convex_fullKleinPolyhedron Γ o F).segment_subset
      (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1
      (orderedDirichletVertex_mem_extremePoints Γ o F hD
        (finRotate (dirichletVertices Γ o F).card i)).1
      (openSegment_subset_segment ℝ _ _ hactualedge)
  have hyD : (γ : Γ)⁻¹ • w ∈ dirichletCell Γ o := by
    rw [hD]
    intro a ha
    exact (dist_le_iff_klein_halfplane o (a • o) _).mpr (hPF a ha)
  have hxδ : x ∈ klein '' dirichletTile Γ o (δ : Γ) := by
    apply (hgerm δ x hxball).mpr
    dsimp only [x]
    rw [add_sub_cancel_left]
    exact (positive_smul_mem_cone_iff _ _ _ t ht).mpr hdir
  obtain ⟨u, hu, he⟩ := hxδ
  have huw : u = w := klein_injective (he.trans hw.symm)
  have hwδ : w ∈ dirichletTile Γ o (δ : Γ) := huw ▸ hu
  have hyTile : (γ : Γ)⁻¹ • w ∈ ((γ : Γ)⁻¹ * (δ : Γ)) • dirichletCell Γ o := by
    rw [mem_smul_set_iff_inv_smul_mem]
    have hh := mem_smul_set_iff_inv_smul_mem.mp hwδ
    simpa only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] using hh
  have htie : dist ((γ : Γ)⁻¹ • w) o =
      dist ((γ : Γ)⁻¹ • w) (((γ : Γ)⁻¹ * (δ : Γ)) • o) := by
    have hh : (γ : Γ)⁻¹ • w ∈ dirichletContact Γ o ((γ : Γ)⁻¹ * (δ : Γ)) := by
      rw [dirichletContact_eq_cell_inter_translate]
      exact ⟨hyD, hyTile⟩
    exact hh.2
  have hn : (γ : Γ)⁻¹ * (δ : Γ) ≠ 1 := by
    intro he
    apply hne
    apply Subtype.ext
    exact inv_mul_eq_one.mp he
  exact nonunit_tie_on_open_edge_eq_label Γ hf o F hD i _ hactualedge _ hn htie

/-- Distinct actual tiles whose unit-circle cone pieces intersect differ by exactly one
of the two original side labels at the actual inverse vertex, including the wrap edge. -/
theorem actual_linked_tiles_neighbor_labels (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) (hne : γ ≠ δ)
    (hlink : ((sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv γ) ∩
      (sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv δ)).Nonempty) :
    (γ : Γ)⁻¹ * (δ : Γ) = actualEdgeLabel Γ hf o F hD
        (incidentVertexIndex Γ hf o F hD z hz hv γ) ∨
      (γ : Γ)⁻¹ * (δ : Γ) = actualEdgeLabel Γ hf o F hD
        ((finRotate (dirichletVertices Γ o F).card).symm
          (incidentVertexIndex Γ hf o F hD z hz hv γ)) := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  have hn (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  obtain ⟨v, hvγ, hvδ⟩ := hlink
  have hv0 : v ≠ 0 := by
    intro he
    have hh := hvγ.1
    simp [he] at hh
  rcases actual_shared_direction_is_neighbor_ray Γ hf o F hD z hz hv γ δ hne v
    hvγ.2 hvδ.2 hv0 with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · left
    have hdir : incidentNextVector Γ hf o F hD z hz hv γ ∈
        incidentChartCone Γ hf o F hD z hz hv δ := by
      rw [he] at hvδ
      exact (positive_smul_mem_cone_iff _ _ _ r hr).mp hvδ.2
    exact incident_neighbor_chord_forces_label Γ hf o F hD z hz hv γ δ hne j (p (next j))
      (hn _) (orderedDirichletVertex_adjacent_ne Γ hf o F hD j) (fun _ h => h) hdir
  · right
    have hdir : incidentPrevVector Γ hf o F hD z hz hv γ ∈
        incidentChartCone Γ hf o F hD z hz hv δ := by
      rw [he] at hvδ
      exact (positive_smul_mem_cone_iff _ _ _ r hr).mp hvδ.2
    have hnj : next (next.symm j) = j := next.apply_symm_apply j
    have hne' : p j ≠ p (next.symm j) := by
      intro hh
      have ha := orderedDirichletVertex_adjacent_ne Γ hf o F hD (next.symm j)
      change p (next.symm j) ≠ p (next (next.symm j)) at ha
      exact ha (hh.symm.trans (congrArg p hnj.symm))
    apply incident_neighbor_chord_forces_label Γ hf o F hD z hz hv γ δ hne (next.symm j)
      (p (next.symm j)) (hn _) hne' ?_ hdir
    intro x hx
    change x ∈ openSegment ℝ (p (next.symm j)) (p (next (next.symm j)))
    rw [hnj, openSegment_symm]
    exact hx

/-- The actual linked inverse-vertex indices are a forward or backward step of the
original endpoint-induced permutation ν=FinRotate∘actualEdgePairing. -/
theorem actual_linked_tiles_cyclic_indices (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) (hne : γ ≠ δ)
    (hlink : ((sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv γ) ∩
      (sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv δ)).Nonempty) :
    incidentVertexIndex Γ hf o F hD z hz hv δ =
        actualVertexCycle Γ hf o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) ∨
      incidentVertexIndex Γ hf o F hD z hz hv δ =
        (actualVertexCycle Γ hf o F hD).symm (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let k := incidentVertexIndex Γ hf o F hD z hz hv δ
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  have hj : klein ((γ : Γ)⁻¹ • z) = p j := incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  have hk : klein ((δ : Γ)⁻¹ • z) = p k := incidentVertexIndex_spec Γ hf o F hD z hz hv δ
  have transport (i : Fin (dirichletVertices Γ o F).card)
      (he : (γ : Γ)⁻¹ * (δ : Γ) = actualEdgeLabel Γ hf o F hD i) :
      p k = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))) (p j) := by
    have hδ : (δ : Γ) = (γ : Γ) * actualEdgeLabel Γ hf o F hD i := by
      rw [← he]
      group
    rw [← hk, hδ, mul_inv_rev, mul_smul]
    rw [← hj, kleinAction_klein]
    rfl
  rcases actual_linked_tiles_neighbor_labels Γ hf o F hD z hz hv γ δ hne hlink with he | he
  · left
    apply orderedDirichletVertex_injective Γ o F hD
    exact (transport j he).trans (actualEdgePairing_endpoints_reverse Γ hf o F hD j).1
  · right
    have hnj : next (next.symm j) = j := next.apply_symm_apply j
    have hstep : p k = p (actualEdgePairing Γ hf o F hD (next.symm j)) := by
      rw [transport (next.symm j) he]
      have hh := (actualEdgePairing_endpoints_reverse Γ hf o F hD (next.symm j)).2
      change kleinAction _ (p (next (next.symm j))) = _ at hh
      rw [hnj] at hh
      exact hh
    have hki := orderedDirichletVertex_injective Γ o F hD hstep
    apply (actualVertexCycle Γ hf o F hD).eq_symm_apply.mpr
    change actualVertexCycle Γ hf o F hD k = j
    rw [hki, actualVertexCycle_apply, actualEdgePairing_involutive]
    exact hnj

/-- The whole actual finite incident star lies in ONE ν cycle. This follows from the
proved real circle-link intersection chains and the actual neighboring-label geometry. -/
theorem actual_incident_indices_same_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) :
    (actualVertexCycle Γ hf o F hD).SameCycle
      (incidentVertexIndex Γ hf o F hD z hz hv γ)
      (incidentVertexIndex Γ hf o F hD z hz hv δ) := by
  have hchain := actual_incident_link_chain Γ hf o F hD z hz hv γ δ
  induction hchain using TransGen.trans_induction_on with
  | @single a b hab =>
    by_cases he : a=b
    · subst b
      exact Equiv.Perm.SameCycle.rfl
    rcases actual_linked_tiles_cyclic_indices Γ hf o F hD z hz hv a b he hab with h | h
    · rw [h]
      exact Equiv.Perm.SameCycle.rfl.apply_right
    · rw [h]
      exact Equiv.Perm.SameCycle.rfl.symm_apply_right
  | trans _ _ hab hbc => exact hab.trans hbc

/-- The actual original Γ-orbit of a finite vertex is exactly the ν-cycle of any of its
true incident inverse vertices. The reverse inclusion uses the already-proved ACTUAL
Γ word on the original closed-disk vertex, not a formal presentation relation. -/
theorem actual_vertex_orbit_iff_same_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) (j : Fin (dirichletVertices Γ o F).card) :
    j ∈ vertexOrbitIndices Γ o F hD z ↔
      (actualVertexCycle Γ hf o F hD).SameCycle
        (incidentVertexIndex Γ hf o F hD z hz hv γ) j := by
  constructor
  · intro hj
    obtain ⟨δ, hδ⟩ := incidentVertexIndex_surjective_on_orbit Γ hf o F hD z hz hv j hj
    rw [← hδ]
    exact actual_incident_indices_same_cycle Γ hf o F hD z hz hv γ δ
  · intro hcycle
    obtain ⟨k, hk⟩ := hcycle.exists_nat_pow_eq
    have hiter : (actualVertexCycle Γ hf o F hD)^[k]
        (incidentVertexIndex Γ hf o F hD z hz hv γ) = j := by
      simpa only [Equiv.Perm.coe_pow] using hk
    let word := actualVertexWord Γ hf o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) k
    have hw := actualVertexWord_action Γ hf o F hD
      (incidentVertexIndex Γ hf o F hD z hz hv γ) k
    rw [hiter, ← incidentVertexIndex_spec Γ hf o F hD z hz hv γ, kleinAction_klein] at hw
    change klein (word • ((γ : Γ)⁻¹ • z)) = orderedDirichletVertex Γ o F hD j at hw
    exact (mem_vertexOrbitIndices Γ o F hD z j).mpr
      ⟨word * (γ : Γ)⁻¹, by rw [mul_smul]; exact hw⟩

/-- Every true incident tile occurs before the true minimal positive ν period, with its
unique actual inverse-vertex index. No finite-star or cycle-exhaustion premise is used. -/
theorem actual_incident_cycle_exhaustion (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) :
    ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD
        (incidentVertexIndex Γ hf o F hD z hz hv γ) ∧
      (actualVertexCycle Γ hf o F hD)^[k]
        (incidentVertexIndex Γ hf o F hD z hz hv γ) =
          incidentVertexIndex Γ hf o F hD z hz hv δ := by
  obtain ⟨k, hk⟩ := (actual_incident_indices_same_cycle Γ hf o F hD z hz hv γ δ).exists_nat_pow_eq
  have hiter : (actualVertexCycle Γ hf o F hD)^[k]
      (incidentVertexIndex Γ hf o F hD z hz hv γ) =
        incidentVertexIndex Γ hf o F hD z hz hv δ := by
    simpa only [Equiv.Perm.coe_pow] using hk
  refine ⟨k % actualVertexPeriod Γ hf o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ),
    Nat.mod_lt _ (actualVertexPeriod_pos Γ hf o F hD _), ?_⟩
  exact Function.iterate_mod_minimalPeriod_eq.trans hiter

/-- Literal bounded-cycle form: the original Γ-orbit vertex indices are exactly the
successive ν iterates before its genuine smallest positive period. -/
theorem actual_vertex_orbit_iff_iterate_before_period (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) (j : Fin (dirichletVertices Γ o F).card) :
    j ∈ vertexOrbitIndices Γ o F hD z ↔
      ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD
          (incidentVertexIndex Γ hf o F hD z hz hv γ) ∧
        (actualVertexCycle Γ hf o F hD)^[k]
          (incidentVertexIndex Γ hf o F hD z hz hv γ) = j := by
  constructor
  · intro hj
    obtain ⟨δ, hδ⟩ := incidentVertexIndex_surjective_on_orbit Γ hf o F hD z hz hv j hj
    rw [← hδ]
    exact actual_incident_cycle_exhaustion Γ hf o F hD z hz hv γ δ
  · rintro ⟨k, _, he⟩
    apply (actual_vertex_orbit_iff_same_cycle Γ hf o F hD z hz hv γ j).mpr
    refine ⟨(k : ℤ), ?_⟩
    simpa only [zpow_natCast, Equiv.Perm.coe_pow] using he

/-- Same original actual-core producer, now with the proved genuine finite vertex orbit
and minimal ν-cycle exhaustiveness on the original quotient geometry. -/
theorem exists_actual_finite_vertex_cycle_identification (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1/8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ z : ℍ, ∀ hz : z ∈ dirichletCell Γ o, ∀ hv : klein z ∈ dirichletVertices Γ o F,
          ∀ γ : incidentTiles Γ o z, ∀ j : Fin (dirichletVertices Γ o F).card,
            j ∈ vertexOrbitIndices Γ o F hD z ↔
              (actualVertexCycle Γ hf o F hD).SameCycle
                (incidentVertexIndex Γ hf o F hD z hz hv γ) j := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, fun z hz hv γ j =>
    actual_vertex_orbit_iff_same_cycle Γ hf o F hD z hz hv γ j⟩

end WP.Geometry.HyperbolicDirichlet
