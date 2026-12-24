import Papers.WP.Proof.Geometry.FullDirichletContactPairing
import Papers.WP.Proof.Geometry.PositiveKleinHullTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CyclicBoundary

namespace WP.Geometry.HyperbolicDirichlet

/-- Every original deck comparison remains nonpositive on the actual whole PF, even when
the group element is not in its chosen finite defining list. -/
theorem deck_comparison_nonpos_on_full (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ) :
    ∀ w ∈ fullKleinPolyhedron Γ o F, kleinDistanceForm o (γ • o) w ≤ 0 := by
  have hclosed : IsClosed {w : ℂ | kleinDistanceForm o (γ • o) w ≤ 0} := by
    apply isClosed_le ?_ continuous_const
    unfold kleinDistanceForm
    fun_prop
  have hsub : klein '' dirichletCell Γ o ⊆ {w | kleinDistanceForm o (γ • o) w ≤ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (dist_le_iff_klein_halfplane o (γ • o) z).mp (hz γ)
  have hh := closure_minimal hsub hclosed
  rw [closure_klein_cell_eq_full Γ hf o F hD] at hh
  exact hh

/-- A nonunit original element with a genuine contact point has a nonconstant comparison.
Freeness is used only to rule out a fixed actual center. -/
theorem contact_comparison_effective (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (o : ℍ) (γ : Γ) (hγ : γ ≠ 1) (w : ℂ) (hw : kleinDistanceForm o (γ • o) w = 0) :
    (kleinComparisonAffine o (γ • o)).contLinear ≠ 0 := by
  intro hlin
  have hh := (kleinComparisonAffine o (γ • o)).contLinear_map_vsub (klein o) w
  rw [hlin, kleinComparisonAffine_apply, kleinComparisonAffine_apply, hw] at hh
  have hozero : kleinDistanceForm o (γ • o) (klein o) = 0 := by
    change 0 = kleinDistanceForm o (γ • o) (klein o) - 0 at hh
    linarith
  have heq := (dist_eq_iff_kleinDistanceForm_zero o (γ • o) o).mpr hozero
  have hd : dist o (γ • o) = 0 := by simpa only [dist_self] using heq.symm
  exact hγ (IsCancelSMul.eq_one_of_smul (dist_eq_zero.mp hd).symm)

/-- Any genuine nondegenerate original closed contact is one of the same actual cyclic
facets.  The element need not belong to F. -/
theorem nondegenerate_closed_contact_is_cyclic_facet (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ) (hγ : γ ≠ 1)
    (hns : ¬ (closedDirichletContact Γ o F γ).Subsingleton) :
    ∃ j : Fin (dirichletVertices Γ o F).card,
      closedDirichletContact Γ o F γ = segment ℝ (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
  classical
  have hn := hns
  change ¬ ∀ x ∈ closedDirichletContact Γ o F γ, ∀ y ∈ closedDirichletContact Γ o F γ, x = y at hn
  push Not at hn
  obtain ⟨w, hw, w', hw', hww'⟩ := hn
  have hlin := contact_comparison_effective Γ o γ hγ w hw.2
  let f : Option F → ℂ →ᴬ[ℝ] ℝ := fun r => match r with
    | none => kleinComparisonAffine o (γ • o)
    | some a => kleinComparisonAffine o ((a : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := by
    ext z
    constructor
    · intro hz a ha
      exact hz (some ⟨a, ha⟩)
    · intro hz r
      cases r with
      | none => exact deck_comparison_nonpos_on_full Γ hf o F hD γ z hz
      | some a => exact hz a a.2
  have hface : affineContact f none = closedDirichletContact Γ o F γ := by
    ext z
    simp only [affineContact, heq, closedDirichletContact, f, kleinComparisonAffine_apply]
  have hExt : IsExtreme ℝ (fullKleinPolyhedron Γ o F) (closedDirichletContact Γ o F γ) := by
    rw [← heq, ← hface]
    exact isExtreme_affineContact f none
  have hcol : Collinear ℝ (closedDirichletContact Γ o F γ) := by
    rw [← hface]
    exact collinear_affineContact f none hlin
  have hcomp : IsCompact (closedDirichletContact Γ o F γ) :=
    (isCompact_fullKleinPolyhedron Γ hf o F hD).of_isClosed_subset
      (isClosed_closedDirichletContact Γ o F γ) (fun _ hz => hz.1)
  obtain ⟨a, b, ha, hb, hseg⟩ := compact_convex_collinear_eq_segment _ hcomp ⟨w, hw⟩
    (convex_closedDirichletContact Γ o F γ) hcol
  have hae := hExt.extremePoints_subset_extremePoints ha
  have hbe := hExt.extremePoints_subset_extremePoints hb
  have hab : a ≠ b := by
    intro he
    apply hns
    rw [hseg, he, segment_same]
    exact Set.subsingleton_singleton
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let m := midpoint ℝ a b
  have hmopen : m ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
  have hmC : m ∈ closedDirichletContact Γ o F γ := by rw [hseg]; exact midpoint_mem_segment a b
  have hmfront : m ∈ frontier (fullKleinPolyhedron Γ o F) :=
    supporting_zero_mem_frontier _ (kleinComparisonAffine o (γ • o)) hlin
      (deck_comparison_nonpos_on_full Γ hf o F hD γ) hmC.1 hmC.2
  rw [frontier_eq_cyclic_neighbour_chords Γ hf o F hD] at hmfront
  obtain ⟨j, hmj⟩ := mem_iUnion.mp hmfront
  obtain ⟨τ, hτ, hτeq⟩ := cyclic_edge_eq_original_contact Γ hf o F hD j
  let f0 : F → ℂ →ᴬ[ℝ] ℝ := fun r => kleinComparisonAffine o ((r : Γ) • o)
  have h0 : affineRegion f0 = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  have hτface : affineContact f0 τ =
      {z ∈ fullKleinPolyhedron Γ o F | kleinDistanceForm o ((τ : Γ) • o) z = 0} := by
    ext z
    simp only [affineContact, h0, f0, kleinComparisonAffine_apply]
  have hmτ : m ∈ affineContact f0 τ := by rw [hτface, hτeq]; exact hmj
  have ha0 : a ∈ affineRegion f0 := by rw [h0]; exact hae.1
  have hb0 : b ∈ affineRegion f0 := by rw [h0]; exact hbe.1
  have haτ := (isExtreme_affineContact f0 τ).left_mem_of_mem_openSegment ha0 hb0 hmτ hmopen
  have hbτ := (isExtreme_affineContact f0 τ).right_mem_of_mem_openSegment ha0 hb0 hmτ hmopen
  have haS : a ∈ segment ℝ (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
    rw [← hτeq, ← hτface]
    exact haτ
  have hbS : b ∈ segment ℝ (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
    rw [← hτeq, ← hτface]
    exact hbτ
  have hp := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  have hq := orderedDirichletVertex_mem_extremePoints Γ o F hD
    (finRotate (dirichletVertices Γ o F).card j)
  have hA := (mem_extremePoints_iff_forall_segment.mp hae).2 _ hp.1 _ hq.1 haS
  have hB := (mem_extremePoints_iff_forall_segment.mp hbe).2 _ hp.1 _ hq.1 hbS
  refine ⟨j, ?_⟩
  rw [hseg]
  rcases hA with hpa | hqa
  · rcases hB with hpb | hqb
    · exact (hab (hpa.symm.trans hpb)).elim
    · rw [hpa, hqb]
  · rcases hB with hpb | hqb
    · rw [hqa, hpb, segment_symm]
    · exact (hab (hqa.symm.trans hqb)).elim

/-- Every actual cyclic side is paired by its original inverse group element with another
actual cyclic side, with the entire closed facets and their ideal endpoints retained.
No side-pairing table or group presentation is an input. -/
theorem exists_actual_cyclic_side_partner (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    ∃ γ : F, ∃ j : Fin (dirichletVertices Γ o F).card,
      closedDirichletContact Γ o F (γ : Γ) =
        segment ℝ (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((γ : Γ)⁻¹ : Γ) : SL(2, ℝ))) ''
        (segment ℝ (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) =
        segment ℝ (orderedDirichletVertex Γ o F hD j)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
  obtain ⟨γ, hγlin, hγcontact⟩ := cyclic_edge_eq_original_contact Γ hf o F hD i
  have he : closedDirichletContact Γ o F (γ : Γ) = _ := hγcontact
  have hn := metric_contact_nonempty_of_closed_segment Γ hf o F hD (γ : Γ) _ _
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i) he
  have hγne : (γ : Γ) ≠ 1 := by
    intro hh
    have hzero : kleinComparisonAffine o ((γ : Γ) • o) = 0 := by
      rw [hh, one_smul]
      ext z
      rw [kleinComparisonAffine_apply]
      change kleinDistanceForm o o z = 0
      simp [kleinDistanceForm]
    apply hγlin
    rw [hzero]
    rfl
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (((γ : Γ)⁻¹ : Γ) : SL(2, ℝ))
  have himg := kleinAction_image_closed_contact Γ hf o F hD (γ : Γ) hn
  have hns : ¬ (closedDirichletContact Γ o F (γ : Γ)⁻¹).Subsingleton := by
    intro hs
    let a := orderedDirichletVertex Γ o F hD i
    let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
    have haC : a ∈ closedDirichletContact Γ o F (γ : Γ) := by rw [he]; exact left_mem_segment ℝ _ _
    have hbC : b ∈ closedDirichletContact Γ o F (γ : Γ) := by rw [he]; exact right_mem_segment ℝ _ _
    have hga : kleinAction g a ∈ closedDirichletContact Γ o F (γ : Γ)⁻¹ := by
      rw [← himg]
      exact ⟨a, haC, rfl⟩
    have hgb : kleinAction g b ∈ closedDirichletContact Γ o F (γ : Γ)⁻¹ := by
      rw [← himg]
      exact ⟨b, hbC, rfl⟩
    have hab := kleinAction_injOn_closedDisk g
      (fullKleinPolyhedron_subset_disk Γ hf o F hD haC.1)
      (fullKleinPolyhedron_subset_disk Γ hf o F hD hbC.1) (hs hga hgb)
    exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i hab
  obtain ⟨j, hj⟩ := nondegenerate_closed_contact_is_cyclic_facet Γ hf o F hD
    (γ : Γ)⁻¹ (inv_ne_one.mpr hγne) hns
  refine ⟨γ, j, he, ?_⟩
  rw [← he, himg, hj]

/-- The actual paired image of an ideal point remains on the actual Euclidean ideal circle.
The polynomial norm lemma is reused from the independently accepted Given-SL package. -/
theorem paired_ideal_point_mem_opposite_contact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ)
    (hn : (dirichletContact Γ o γ).Nonempty) (w : ℂ)
    (hw : w ∈ closedDirichletContact Γ o F γ) (hwn : ‖w‖ = 1) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) w ∈
        closedDirichletContact Γ o F γ⁻¹ ∧
      ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) w‖ = 1 := by
  constructor
  · rw [← kleinAction_image_closed_contact Γ hf o F hD γ hn]
    exact ⟨w, hw, rfl⟩
  · apply norm_kleinAction_of_norm_one _ w ?_ hwn
    exact (kleinActionDenom_pos_closed _ w hwn.le).ne'

/-- Original-group existence of whole cyclic side partners on the same actual core-centered
Dirichlet polygon.  A finite involution and its fixed-point properties are separate targets. -/
theorem exists_actual_dirichlet_cyclic_side_partners (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ i : Fin (dirichletVertices Γ o F).card,
          ∃ γ : F, ∃ j : Fin (dirichletVertices Γ o F).card,
            closedDirichletContact Γ o F (γ : Γ) =
              segment ℝ (orderedDirichletVertex Γ o F hD i)
                (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((γ : Γ)⁻¹ : Γ) : SL(2, ℝ))) ''
              (segment ℝ (orderedDirichletVertex Γ o F hD i)
                (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) =
              segment ℝ (orderedDirichletVertex Γ o F hD j)
                (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, exists_actual_cyclic_side_partner Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
