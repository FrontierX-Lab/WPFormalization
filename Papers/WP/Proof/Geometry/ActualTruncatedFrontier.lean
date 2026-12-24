import Papers.WP.Proof.Geometry.ActualIdealTruncation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- The original upper-half-plane frontier is exactly the finite original geodesic
sides, obtained by the actual open Klein homeomorphism and the accepted full PF cycle. -/
theorem frontier_dirichletCell_eq_cyclic_preimages (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    frontier (dirichletCell Γ o) = ⋃ j : Fin (dirichletVertices Γ o F).card,
      klein ⁻¹' actualCyclicEdge Γ o F hD j := by
  have hop : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hpre : klein ⁻¹' fullKleinPolyhedron Γ o F = dirichletCell Γ o := by
    ext z
    constructor
    · intro hz
      rw [hD]
      exact fun γ hγ => (dist_le_iff_klein_halfplane o (γ • o) z).mpr (hz γ hγ)
    · intro hz γ hγ
      exact (dist_le_iff_klein_halfplane o (γ • o) z).mp ((hD ▸ hz) γ hγ)
  calc
    frontier (dirichletCell Γ o) = klein ⁻¹' frontier (fullKleinPolyhedron Γ o F) := by
      rw [hop.preimage_frontier_eq_frontier_preimage continuous_klein, hpre]
    _ = _ := by
      rw [frontier_eq_cyclic_neighbour_chords Γ hf o F hD, preimage_iUnion]
      rfl

/-- The retained part of an ORIGINAL cyclic side in the true actual depth core lift.
This definition alone does not assert that the intersection is one nondegenerate arc. -/
def actualRetainedSide (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (δ : ℝ) (j : Fin (dirichletVertices Γ o F).card) : Set ℍ :=
  (klein ⁻¹' actualCyclicEdge Γ o F hD j) ∩ actualTruncatedCell Γ o δ

/-- Each retained piece is an actual compact subset of its original geodesic side. -/
theorem isCompact_actualRetainedSide (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ) (hδ : 0 < δ)
    (j : Fin (dirichletVertices Γ o F).card) : IsCompact (actualRetainedSide Γ o F hD δ j) := by
  apply (isCompact_actualTruncatedCell Γ hf o δ hδ).inter_left
  rw [← actualEdgeLabel_contact Γ hf o F hD j]
  exact (isClosed_closedDirichletContact Γ o F (actualEdgeLabel Γ hf o F hD j)).preimage
    continuous_klein

/-- Every original primitive displacement boundary point lying in D is a true
frontier point of the ACTUAL upstairs depth core, not an auxiliary polygon. -/
theorem primitive_boundary_mem_truncated_frontier (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q δ : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hδ : 0 < δ) (hδquarter : δ < 1 / 4) (z : ℍ) (hzD : z ∈ dirichletCell Γ o)
    (hz : dist z ((γ : SL(2, ℝ)) • z) = 2 * δ) :
    z ∈ frontier (actualTruncatedCell Γ o δ) := by
  have hzS : z ∈ actualTruncatedCell Γ o δ :=
    ⟨hzD, projection_mem_core_of_primitive_boundary Γ γ hγ δ hδquarter z hz⟩
  have hcl : z ∈ closure (displacementRegion (γ : SL(2, ℝ)) δ) := by
    rw [closure_parabolic_displacementRegion P γ q hform hq δ hδ]
    exact hz.le
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hzS, closure_mono
    (primitive_displacement_subset_truncated_compl Γ o γ hγ δ) hcl⟩

/-- Complete frontier decomposition after the proved actual ideal-cap removal. Each
horocycle piece is the genuine continuous/injective arc from the preceding packet. -/
theorem frontier_actualTruncatedCell_eq_sides_and_cuts (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
    (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (δ : ℝ) (hδ : 0 < δ) (hδe : δ < 1 / 8)
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
    (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
      actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ) :
    frontier (actualTruncatedCell Γ o δ) =
      (⋃ j : Fin (dirichletVertices Γ o F).card, actualRetainedSide Γ o F hD δ j) ∪
      ⋃ i : ActualIdealIndex Γ o F hD,
        range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
          (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
          (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))) := by
  classical
  let S := actualTruncatedCell Γ o δ
  let Y (i : ActualIdealIndex Γ o F hD) := actualHorocycleHeight (q i) δ
  have hSD : S ⊆ dirichletCell Γ o := fun _ hz => hz.1
  have hclosed : IsClosed S := (isCompact_actualTruncatedCell Γ hf o δ hδ).isClosed
  have hm (z : ℍ) : z ∈ S ↔ z ∈ dirichletCell Γ o ∧
      ∀ i : ActualIdealIndex Γ o F hD, ((P i)⁻¹ • z).im ≤ Y i := by
    simp only [S, hcut, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt, Y]
  have hret (z : ℍ) : z ∈ ⋃ j, actualRetainedSide Γ o F hD δ j ↔
      z ∈ frontier (dirichletCell Γ o) ∧ z ∈ S := by
    rw [frontier_dirichletCell_eq_cyclic_preimages Γ hf o F hD]
    simp only [actualRetainedSide, mem_iUnion, mem_inter_iff, exists_and_right, S]
  ext z
  constructor
  · intro hzF
    have hzS := hclosed.frontier_subset hzF
    by_cases hzDF : z ∈ frontier (dirichletCell Γ o)
    · exact Or.inl ((hret z).mpr ⟨hzDF, hzS⟩)
    have hzDI : z ∈ interior (dirichletCell Γ o) := by
      by_contra hn
      exact hzDF ((mem_frontier_iff_notMem_interior (hSD hzS)).mpr hn)
    by_cases hall : ∀ i : ActualIdealIndex Γ o F hD, ((P i)⁻¹ • z).im < Y i
    · have he (i : ActualIdealIndex Γ o F hD) :
          ∀ᶠ w : ℍ in 𝓝 z, ((P i)⁻¹ • w).im < Y i :=
        (isOpen_lt (UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹))
          continuous_const).mem_nhds (hall i)
      have hnh : S ∈ 𝓝 z := Filter.mem_of_superset
        (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hzDI) (eventually_all.mpr he))
        (fun w hw => (hm w).mpr ⟨hw.1, fun i => (hw.2 i).le⟩)
      exact ((mem_frontier_iff_notMem_interior hzS).mp hzF
        (mem_interior_iff_mem_nhds.mpr hnh)).elim
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have heq : ((P i)⁻¹ • z).im = Y i := le_antisymm (((hm z).mp hzS).2 i) hi
      right
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [actual_horocycle_cut_arc_range Γ hf o F hD i (P i) (hpole i) _ _ (hhigh i)]
      exact ⟨hSD hzS, heq⟩
  · rintro (hzR | hzC)
    · obtain ⟨hzD, hzS⟩ := (hret z).mp hzR
      apply (mem_frontier_iff_notMem_interior hzS).mpr
      intro hzI
      exact (mem_frontier_iff_notMem_interior (hSD hzS)).mp hzD (interior_mono hSD hzI)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
      rw [actual_horocycle_cut_arc_range Γ hf o F hD i (P i) (hpole i) _ _ (hhigh i)] at hi
      apply primitive_boundary_mem_truncated_frontier Γ o (γ i) (hprim i) (P i) (q i) δ
        (hq i) (hform i) hδ (by linarith) z hi.1
      exact (actualHorocycleHeight_displacement (P i) (γ i) (q i) δ
        (hform i) (hq i) hδ z).mpr hi.2

/-- Complete same-object output: the original core lift is exactly the finite ideal-cap
cut and its ENTIRE frontier consists of retained original sides and true horocycle arcs.
The retained side intersections are not asserted here to be nondegenerate single arcs. -/
theorem exists_actual_exact_truncated_frontier (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (rBound : ℝ) (hBound : 0 < rBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ), δ < rBound ∧ δ < 1 / 8 ∧
      ∃ hq : ∀ i, q i ≠ 0,
      (∀ i : ActualIdealIndex Γ o F hD,
        γ i ∈ finiteMeetingPrimitiveLifts Γ hf o ho ∧
        (inFrame (P i) (γ i) = unipotent (q i) ∨ inFrame (P i) (γ i) = -unipotent (q i)) ∧
        orderedDirichletVertex Γ o F hD i =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) ∧
      IsCompact (actualTruncatedCell Γ o δ) ∧
      actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im} ∧
      frontier (actualTruncatedCell Γ o δ) =
        (⋃ j : Fin (dirichletVertices Γ o F).card, actualRetainedSide Γ o F hD δ j) ∪
        ⋃ i : ActualIdealIndex Γ o F hD,
          range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
            (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
            (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))) ∧
      (∀ i : ActualIdealIndex Γ o F hD,
        let Y := actualHorocycleHeight (q i) δ
        let hY := actualHorocycleHeight_pos (q i) δ (hq i) hδ
        let arc := framedHorocycleArc (P i) Y hY (idealCornerLeft Γ o F hD i (P i))
          (idealCornerRight Γ o F hD i (P i))
        Continuous arc ∧ Function.Injective arc ∧ range arc ⊆ frontier (actualTruncatedCell Γ o δ) ∧
        klein (arc 0) ∈ openSegment ℝ
          (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
          (orderedDirichletVertex Γ o F hD i) ∧
        klein (arc 1) ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) ∧
      (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i)) ∧
      Pairwise (fun i j => Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) := by
  classical
  obtain ⟨γ, P, q, hdata⟩ := exists_actual_ideal_frame_family Γ hf o ho F hD
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hdata i).1).1
  have hq (i) := (hdata i).2.1
  have hform (i) := (hdata i).2.2.1
  have hpole (i) := (hdata i).2.2.2
  obtain ⟨δ, hδ, hδrBound, hδe, hcut, hhigh, havoid, hdisj⟩ :=
    exists_exact_ideal_truncation_depth Γ hf o ho F hD γ P q hprim hq hform hpole rBound hBound
  have hfront := frontier_actualTruncatedCell_eq_sides_and_cuts Γ hf o F hD
    γ P q hprim hq hform hpole δ hδ hδe hcut hhigh
  refine ⟨γ, P, q, δ, hδ, hδrBound, hδe, hq,
    (fun i => ⟨(hdata i).1, hform i, hpole i⟩),
    isCompact_actualTruncatedCell Γ hf o δ hδ, hcut, hfront, ?_, havoid, hdisj⟩
  intro i
  obtain ⟨_, _, hL, hR⟩ := actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ
    (hq i) hδ (hpole i) (hhigh i) (havoid i)
  refine ⟨continuous_framedHorocycleArc _ _ _ _ _, framedHorocycleArc_injective _ _ _ _ _
    (exists_ideal_corner_high_strip Γ hf o F hD i (P i) (hpole i)).1, ?_, ?_, ?_⟩
  · intro z hz
    rw [hfront]
    exact Or.inr (mem_iUnion.mpr ⟨i, hz⟩)
  · simpa using hR
  · simpa using hL

/-- The no-ideal branch is a genuine conclusion about the same original core lift:
sufficiently deep cuts remove nothing from D, without a nonempty cusp assumption. -/
theorem exists_depth_truncated_eq_cell_of_no_ideal (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    [IsEmpty (ActualIdealIndex Γ o F hD)] (rBound : ℝ) (hBound : 0 < rBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < rBound ∧ δ < 1 / 8 ∧ actualTruncatedCell Γ o δ = dirichletCell Γ o := by
  obtain ⟨_, _, _, δ, hδ, hδrBound, hδe, _, _, _, hcut, _⟩ :=
    exists_actual_exact_truncated_frontier Γ hf o ho F hD rBound hBound
  exact ⟨δ, hδ, hδrBound, hδe, by simpa using hcut⟩

end WP.Geometry.HyperbolicDirichlet
