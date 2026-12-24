import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.EndpointGerms

/-! Actual local-flat edge charts for the SAME original two-circle network. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.EdgeCharts

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicGaussBonnet

/-- A strict interior parameter has no endpoint identification. -/
theorem interior_not_endpoint {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    t ∉ ({0, 1} : Set unitInterval) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro (h | h)
  · exact (ne_of_gt ht.1) h
  · exact (ne_of_lt ht.2) h

theorem interior_parameter_unique (Gamma : SurfaceGroup) {a : PSL2}
    (hf : parameterFibers Gamma selfAllowed a a) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) (s : unitInterval)
    (he : projectedSegment Gamma a s = projectedSegment Gamma a t) : s = t := by
  rcases hf s t he with h | h | h
  · exact h
  · exact False.elim ((ne_of_lt ht.2) (congrArg Prod.snd h))
  · exact False.elim ((ne_of_gt ht.1) (congrArg Prod.snd h))

theorem interior_no_other (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (hf : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (i j : Fin 2) (hne : i ≠ j) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) (s : unitInterval) :
    projectedSegment Gamma (a i) t ≠ projectedSegment Gamma (a j) s := by
  intro he
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact interior_not_endpoint ht (hf t s he).1
  · exact interior_not_endpoint ht (hf s t he.symm).2

/-- Every nonvertex point has a genuine native quotient chart in which the
WHOLE original network support is precisely one original chord. -/
theorem exists_interior_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (i : Fin 2) (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma),
      projection Gamma = e ∧ e.symm (projectedSegment Gamma (a i) t) = segment (a i) t ∧
      ∃ V : Set (OrbitSurface Gamma), IsOpen V ∧ projectedSegment Gamma (a i) t ∈ V ∧
        V ⊆ e.target ∧ ∀ x ∈ V,
          x ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔
            e.symm x ∈ range (segment (a i)) := by
  classical
  let : T2Space (OrbitSurface Gamma) := CompactTopology.native_t2Space Gamma
  obtain ⟨e, he, hpi⟩ := CompactTopology.projection_isLocalHomeomorph Gamma (segment (a i) t)
  have hc (j : Fin 2) : Continuous (segment (a j)) :=
    continuous_segment.comp (continuous_const.prodMk continuous_id)
  have hp (j : Fin 2) : Continuous (projectedSegment Gamma (a j)) :=
    (continuous_projection Gamma).comp (hc j)
  let bad : Set unitInterval := {s | segment (a i) s ∉ e.source}
  have hbad : IsCompact bad := (e.open_source.preimage (hc i)).isClosed_compl.isCompact
  let other : Set (OrbitSurface Gamma) :=
    ⋃ j : {j : Fin 2 // j ≠ i}, range (projectedSegment Gamma (a j.val))
  let K := projectedSegment Gamma (a i) '' bad ∪ other
  have hother : IsClosed other := isClosed_iUnion_of_finite
    (fun j => (isCompact_range (hp j.val)).isClosed)
  have hK : IsClosed K := ((hbad.image (hp i)).isClosed).union hother
  have hnK : projectedSegment Gamma (a i) t ∉ K := by
    rintro (⟨s, hs, hst⟩ | ho)
    · have hst' := interior_parameter_unique Gamma (hf i) ht s hst
      subst s
      exact hs he
    · obtain ⟨j, s, hs⟩ := mem_iUnion.mp ho
      exact interior_no_other Gamma a hcross i j.val j.property.symm ht s hs.symm
  let V := e.target \ K
  have hV : IsOpen V := IsOpen.sdiff e.open_target hK
  have hpoint : projectedSegment Gamma (a i) t ∈ V := by
    refine ⟨?_, hnK⟩
    have hh := e.map_source he
    rwa [← hpi] at hh
  have hcenter : e.symm (projectedSegment Gamma (a i) t) = segment (a i) t := by
    have hh := e.left_inv he
    rwa [← hpi] at hh
  refine ⟨e, hpi, hcenter, V, hV, hpoint, fun _ h => h.1, ?_⟩
  intro x hx
  have hchart : projection Gamma (e.symm x) = x := by
    rw [hpi]
    exact e.right_inv hx.1
  constructor
  · intro hm
    obtain ⟨j, s, hs⟩ := mem_iUnion.mp hm
    by_cases hji : j = i
    · subst j
      have hsource : segment (a i) s ∈ e.source := by
        by_contra hn
        exact hx.2 (Or.inl ⟨s, hn, hs⟩)
      have hleft : e (segment (a i) s) = x := (congrFun hpi _).symm.trans hs
      have hh := e.left_inv hsource
      rw [hleft] at hh
      exact ⟨s, hh.symm⟩
    · exact False.elim (hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, s, hs⟩)))
  · rintro ⟨s, hs⟩
    exact mem_iUnion.mpr ⟨i, s, (congrArg (projection Gamma) hs).trans hchart⟩

/-- The same native edge chart has the actual straight radial Klein graph;
its center parameter is strictly interior, not a vertex or endpoint. -/
theorem exists_interior_radial_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (i : Fin 2) (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma), projection Gamma = e ∧
      klein (e.symm (projectedSegment Gamma (a i) t)) = (t : ℝ) • radialVector (a i) ∧
      ∃ V : Set (OrbitSurface Gamma), IsOpen V ∧ projectedSegment Gamma (a i) t ∈ V ∧
        V ⊆ e.target ∧ ∀ x ∈ V,
          x ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔
            ∃ s : unitInterval, klein (e.symm x) = (s : ℝ) • radialVector (a i) := by
  obtain ⟨e, hpi, hcenter, V, hV, hpoint, hVT, hgraph⟩ :=
    exists_interior_chart Gamma a hf hcross i t ht
  refine ⟨e, hpi, ?_, V, hV, hpoint, hVT, ?_⟩
  · rw [hcenter, klein_segment]
  · intro x hx
    rw [hgraph x hx]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, (congrArg klein hs).symm.trans (klein_segment (a i) s)⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, klein_injective ((klein_segment (a i) s).trans hs.symm)⟩

end WP.V5.Local.ConformalWitness.EdgeCharts
