import Papers.WP.Proof.Local.ConformalWitness.EdgeCharts.FiniteCover

/-! Injective open neighborhoods of the SAME compact interior chord intervals,
with an exact whole-network graph in the actual quotient. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ThinTubes

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.EdgeCharts

/-- The original parameter fibers give injectivity on the whole compact
interior subarc, rather than just at each separately chosen chart center. -/
theorem projection_injOn_interior_arc (Gamma : SurfaceGroup) {a : PSL2}
    (hf : parameterFibers Gamma selfAllowed a a) (s t : unitInterval)
    (hs : 0 < s) (ht : t < 1) :
    (segment a '' Icc s t).InjOn (projection Gamma) := by
  rintro z ⟨u, hu, rfl⟩ w ⟨v, hv, rfl⟩ he
  have huv : u = v := interior_parameter_unique Gamma hf
    ⟨lt_of_lt_of_le hs hv.1, lt_of_le_of_lt hv.2 ht⟩ u he
  exact congrArg (segment a) huv

/-- One actual open tube around an entire original compact interior arc.
The whole projected two-circle network inside it is exactly this same chord.
The arbitrary original open U is retained, with no new surface hypothesis. -/
theorem exists_interior_tube (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (i : Fin 2) (s t : unitInterval) (hs : 0 < s) (ht : t < 1)
    (U : Set (OrbitSurface Gamma)) (hU : IsOpen U)
    (hNU : (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ⊆ U) :
    ∃ W : Set ℍ, IsOpen W ∧ segment (a i) '' Icc s t ⊆ W ∧
      W ⊆ projection Gamma ⁻¹' U ∧ W.InjOn (projection Gamma) ∧
      ∀ z ∈ W,
        projection Gamma z ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔
          z ∈ range (segment (a i)) := by
  classical
  let : T2Space (OrbitSurface Gamma) := CompactTopology.native_t2Space Gamma
  have hc (j : Fin 2) : Continuous (segment (a j)) :=
    continuous_segment.comp (continuous_const.prodMk continuous_id)
  have hp (j : Fin 2) : Continuous (projectedSegment Gamma (a j)) :=
    (continuous_projection Gamma).comp (hc j)
  have hK : IsCompact (segment (a i) '' Icc s t) := isCompact_Icc.image (hc i)
  obtain ⟨W0, hW0, hKW0, hW0inj⟩ :=
    (projection_injOn_interior_arc Gamma (hf i) s t hs ht).exists_isOpen_superset hK
      (fun _ _ => (continuous_projection Gamma).continuousAt) (fun z _ => by
        obtain ⟨e, he, hpi⟩ := CompactTopology.projection_isLocalHomeomorph Gamma z
        refine ⟨e.source, e.open_source.mem_nhds he, ?_⟩
        rw [hpi]
        exact e.injOn)
  let bad : Set unitInterval := {u | segment (a i) u ∉ W0}
  have hbad : IsCompact bad := (hW0.preimage (hc i)).isClosed_compl.isCompact
  let other : Set (OrbitSurface Gamma) :=
    ⋃ j : {j : Fin 2 // j ≠ i}, range (projectedSegment Gamma (a j.val))
  let B := projectedSegment Gamma (a i) '' bad ∪ other
  have hother : IsClosed other := isClosed_iUnion_of_finite
    (fun j => (isCompact_range (hp j.val)).isClosed)
  have hB : IsClosed B := (hbad.image (hp i)).isClosed.union hother
  have hKB (u : unitInterval) (hu : u ∈ Icc s t) :
      projectedSegment Gamma (a i) u ∉ B := by
    have hui : u ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_lt_of_le hs hu.1, lt_of_le_of_lt hu.2 ht⟩
    rintro (⟨v, hv, he⟩ | ho)
    · have hvu := interior_parameter_unique Gamma (hf i) hui v he
      subst v
      exact hv (hKW0 ⟨u, hu, rfl⟩)
    · obtain ⟨j, v, he⟩ := mem_iUnion.mp ho
      exact interior_no_other Gamma a hcross i j.val j.property.symm hui v he.symm
  let W := W0 ∩ projection Gamma ⁻¹' (U \ B)
  have hW : IsOpen W := hW0.inter ((IsOpen.sdiff hU hB).preimage (continuous_projection Gamma))
  refine ⟨W, hW, ?_, fun _ hz => hz.2.1, hW0inj.mono inter_subset_left, ?_⟩
  · rintro z ⟨u, hu, rfl⟩
    exact ⟨hKW0 ⟨u, hu, rfl⟩, hNU (mem_iUnion.mpr ⟨i, u, rfl⟩), hKB u hu⟩
  · intro z hz
    constructor
    · intro hgraph
      obtain ⟨j, u, he⟩ := mem_iUnion.mp hgraph
      by_cases hji : j = i
      · subst j
        have huW : segment (a i) u ∈ W0 := by
          by_contra hnot
          exact hz.2.2 (Or.inl ⟨u, hnot, he⟩)
        exact ⟨u, hW0inj huW hz.1 he⟩
      · exact False.elim (hz.2.2 (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, u, he⟩)))
    · rintro ⟨u, rfl⟩
      exact mem_iUnion.mpr ⟨i, u, rfl⟩

end WP.V5.Local.ConformalWitness.ThinTubes
