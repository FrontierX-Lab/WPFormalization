import Papers.WP.Proof.Local.ConformalWitness.EdgeCharts.InteriorCharts

/-! Every point of the SAME actual compact two-circle support has its true
root-star or single-edge coordinate graph. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.EdgeCharts

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicGaussBonnet

/-- No additional chart existence or local-flatness field is assumed. -/
theorem exists_support_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1))
    (x : OrbitSurface Gamma) (hx : x ∈ ⋃ i : Fin 2, range (projectedSegment Gamma (a i))) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma), ∃ V : Set (OrbitSurface Gamma),
      projection Gamma = e ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ e.target ∧
      ((x = root Gamma ∧ klein (e.symm x) = 0 ∧
        ∀ y ∈ V, y ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔
          ∃ j : Fin 2, ∃ s : unitInterval,
            klein (e.symm y) = (s : ℝ) • radialVector (a j) ∨
            klein (e.symm y) = (s : ℝ) • radialVector (a j)⁻¹) ∨
      ∃ i : Fin 2, ∃ t : unitInterval, t ∈ Ioo (0 : unitInterval) 1 ∧
        projectedSegment Gamma (a i) t = x ∧
        klein (e.symm x) = (t : ℝ) • radialVector (a i) ∧
        ∀ y ∈ V, y ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔
          ∃ s : unitInterval, klein (e.symm y) = (s : ℝ) • radialVector (a i)) := by
  by_cases hroot : x = root Gamma
  · subst x
    obtain ⟨e, hpi, hcenter, V, hV, hm, hVT, hgraph⟩ := exists_root_radial_chart Gamma a ha hf
    refine ⟨e, V, hpi, hV, hm, hVT, Or.inl ⟨rfl, ?_, hgraph⟩⟩
    rw [hcenter, klein_root]
  · obtain ⟨i, t, hpoint⟩ := mem_iUnion.mp hx
    have ht0 : t ≠ 0 := by
      intro he
      subst t
      apply hroot
      exact hpoint.symm.trans (by simp only [projectedSegment, segment_zero, root])
    have ht1 : t ≠ 1 := by
      intro he
      subst t
      apply hroot
      exact hpoint.symm.trans (by
        have hh := projection_smul Gamma ⟨a i, ha i⟩ UpperHalfPlane.I
        change projection Gamma (a i • UpperHalfPlane.I) = projection Gamma UpperHalfPlane.I at hh
        simpa only [projectedSegment, segment_one, root] using hh)
    have ht : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne bot_le ht0.symm, lt_of_le_of_ne le_top ht1⟩
    obtain ⟨e, hpi, hcenter, V, hV, hm, hVT, hgraph⟩ :=
      exists_interior_radial_chart Gamma a hf hcross i t ht
    rw [hpoint] at hcenter hm
    exact ⟨e, V, hpi, hV, hm, hVT, Or.inr ⟨i, t, ht, hpoint, hcenter, hgraph⟩⟩

/-- The support is genuinely compact in the original quotient topology. -/
theorem support_isCompact (Gamma : SurfaceGroup) (a : Fin 2 → PSL2) :
    IsCompact (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) := by
  apply isCompact_iUnion
  intro i
  exact isCompact_range ((continuous_projection Gamma).comp
    (continuous_segment.comp (continuous_const.prodMk continuous_id)))

end WP.V5.Local.ConformalWitness.EdgeCharts
