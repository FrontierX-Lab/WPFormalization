import Papers.WP.Proof.Geometry.HoroballKleinBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- Every actual ideal vertex is the unique ideal point of an original primitive cusp
lift meeting this same cell. The cusp and signed frame are produced from finite area,
the actual compact-low cover and the original full-PF closure, rather than assumed. -/
theorem exists_actual_ideal_vertex_cusp (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  classical
  let v := orderedDirichletVertex Γ o F hD i
  obtain ⟨P, q, Y, _, hdata, K, hK, _, _, _, _, _, hcover⟩ :=
    exists_compact_low_cusp_cover Γ hf o ho
  have hsub : klein '' dirichletCell Γ o ⊆ klein '' K ∪
      ⋃ j : finiteMeetingPrimitiveLifts Γ hf o ho,
        klein '' {z : ℍ | Y j < ((P j)⁻¹ • z).im} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hcover hz with hzK | hzH
    · exact Or.inl ⟨z, hzK, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hzH
      exact Or.inr (mem_iUnion.mpr ⟨j, z, hj, rfl⟩)
  have hv : v ∈ closure (klein '' dirichletCell Γ o) := by
    rw [closure_klein_cell_eq_full Γ hf o F hD]
    exact (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1
  have hm := closure_mono hsub hv
  rw [closure_union, (hK.image continuous_klein).isClosed.closure_eq,
    closure_iUnion_of_finite] at hm
  rcases hm with hm | hm
  · obtain ⟨z, _, hz⟩ := hm
    have hh := klein_norm_lt_one z
    rw [hz] at hh
    exact (not_lt_of_ge hi.ge hh).elim
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    have hq : q j ≠ 0 := (hdata j).1
    have hcut : 0 < |q j| / (2*Real.sinh (1 / 8)) :=
      div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))
    have hY : 0 < Y j := hcut.trans (hdata j).2.2.1
    exact ⟨j, j.property, P j, q j, hq, (hdata j).2.1,
      ideal_mem_closure_klein_framed_height (P j) (Y j) hY v hi hj⟩

/-- The same actual center and full polygon simultaneously realize the cusp endpoint
identification for every original norm-one vertex. -/
theorem exists_actual_ideal_vertex_cusps (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, ∃ ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8),
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ i : Fin (dirichletVertices Γ o F).card, ‖orderedDirichletVertex Γ o F hD i‖ = 1 →
          ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
            (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
            orderedDirichletVertex Γ o F hD i =
              kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, fun i hi => exists_actual_ideal_vertex_cusp Γ hf o ho F hD i hi⟩

end WP.Geometry.HyperbolicDirichlet
