import Papers.WP.Proof.Geometry.ActualBoundaryArcFibers
import Papers.WP.Proof.Topology.PlanarJordanBridge
import Vendor.PlanarJordan.Schoenflies.JordanClosed

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Topology.CyclicArcCircle WP.Topology.PlanarJordanBridge

namespace WP.Topology.CyclicArcCircle

/-- Membership of a closed set is constant on each connected component away from its
frontier. This does not presume that the original interior is connected. -/
theorem connected_region_subset_interior {X : Type*} [TopologicalSpace X]
    (S U : Set X) (hS : IsClosed S) (hU : IsPreconnected U)
    (hUF : Disjoint U (frontier S)) (hUS : (U ∩ S).Nonempty) : U ⊆ interior S := by
  apply IsPreconnected.subset_left_of_subset_union isOpen_interior hS.isOpen_compl
    (disjoint_left.mpr (fun _ hi ho => ho (interior_subset hi))) _ _ hU
  · intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inl (Classical.not_not.mp ((mem_frontier_iff_notMem_interior hxs).not.mp
        (fun hxf => disjoint_left.mp hUF hx hxf)))
    · exact Or.inr hxs
  · obtain ⟨x, hxU, hxS⟩ := hUS
    refine ⟨x, hxU, ?_⟩
    exact Classical.not_not.mp ((mem_frontier_iff_notMem_interior hxS).not.mp
      (fun hxf => disjoint_left.mp hUF hxU hxf))

/-- A compact set with nonempty interior and a genuine Jordan frontier is the actual
bounded closed fill. No disk or connected-interior hypothesis is supplied. -/
theorem compact_eq_jordan_closed_fill (S : Set Schoenflies.Plane) (hS : IsCompact S)
    (hi : (interior S).Nonempty) (hJ : Schoenflies.IsJordanCurve (frontier S)) :
    S = frontier S ∪ Schoenflies.inside (frontier S) := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hout : Disjoint (Schoenflies.outside (frontier S)) S := by
    apply disjoint_left.mpr
    intro x hxO hxS
    have hsub := connected_region_subset_interior S (Schoenflies.outside (frontier S))
      hS.isClosed hsep.isConnected_outside.isPreconnected
      (disjoint_left.mpr (fun _ ho hf => Schoenflies.outside_subset_compl ho hf))
      ⟨x, hxO, hxS⟩
    exact hsep.not_isBounded_outside (hS.isBounded.subset
      (fun _ hx => interior_subset (hsub hx)))
  obtain ⟨x, hx⟩ := hi
  have hxC : x ∉ frontier S := (mem_frontier_iff_notMem_interior (interior_subset hx)).not.mpr
    (not_not.mpr hx)
  have hxIO : x ∈ Schoenflies.inside (frontier S) ∪ Schoenflies.outside (frontier S) := by
    rw [Schoenflies.inside_union_outside]
    exact hxC
  have hxI : x ∈ Schoenflies.inside (frontier S) := hxIO.resolve_right
    (fun hxO => disjoint_left.mp hout hxO (interior_subset hx))
  have hin := connected_region_subset_interior S (Schoenflies.inside (frontier S))
    hS.isClosed hsep.isConnected_inside.isPreconnected
    (disjoint_left.mpr (fun _ ho hf => Schoenflies.inside_subset_compl ho hf))
    ⟨x, hxI, interior_subset hx⟩
  apply subset_antisymm
  · intro z hz
    by_cases hzF : z ∈ frontier S
    · exact Or.inl hzF
    · have hzIO : z ∈ Schoenflies.inside (frontier S) ∪ Schoenflies.outside (frontier S) := by
        rw [Schoenflies.inside_union_outside]
        exact hzF
      exact Or.inr (hzIO.resolve_right (fun h => disjoint_left.mp hout h hz))
  · exact union_subset (frontier_subset_iff_isClosed.mpr hS.isClosed)
      (fun _ hz => interior_subset (hin hz))

end WP.Topology.CyclicArcCircle

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))

variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \ ⋃ i : ActualIdealIndex Γ o F hD,
  {z | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})


variable (γ : ActualIdealIndex Γ o F hD → Γ)
variable (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
variable (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
  HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
  HyperbolicMargulis.inFrame (P i) (γ i) =
    -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
variable (hδe : δ < 1 / 8)

include hf hpole hhigh havoid hdisj hcut γ hprim hform hδe in
/-- The union used by the generic circle is exactly the ORIGINAL actual frontier. -/
theorem actualBoundaryArc_union_eq_frontier :
    arcUnion (actualBoundaryArc Γ o F hD P q δ hq hδ hf) =
      frontier (actualTruncatedCell Γ o δ) := by
  rw [frontier_actualTruncatedCell_eq_arc_ranges Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe]
  ext z
  simp only [arcUnion, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | inl j => exact Or.inl ⟨j, ha⟩
    | inr i => exact Or.inr ⟨i, ha⟩
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · exact ⟨.inl j, hj⟩
    · exact ⟨.inr i, hi⟩

/-- The SAME actual truncated-cell frontier has an actual circle homeomorphism. -/
def actualTruncatedFrontierHomeomorph :
    AddCircle (1 : ℝ) ≃ₜ frontier (actualTruncatedCell Γ o δ) := by
  let j : Fin (dirichletVertices Γ o F).card := ⟨0, by
    have hn := three_le_dirichletVertices_card Γ hf o F hD
    omega⟩
  exact (circleArcHomeomorph (actualBoundaryNext Γ o F hD)
    (actualBoundaryNext_isCycleOn Γ o F hD hf) (.inl j)
    (actualBoundaryArc Γ o F hD P q δ hq hδ hf)
    (continuous_actualBoundaryArc Γ o F hD P q δ hq hδ hf)
    (actualBoundaryArc_join Γ o F hD P q δ hq hδ hf)
    (actualBoundaryArc_fibers Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)).trans
    (Homeomorph.setCongr (actualBoundaryArc_union_eq_frontier Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe))

/-- The real Klein map is an open embedding into the AMBIENT complex plane. -/
theorem isOpenMap_klein_actual : IsOpenMap klein := by
  exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap

include hf hδ in
/-- The ambient complex frontier is exactly the actual Klein image of the true frontier.
Compactness excludes extra boundary points on the unit circle. -/
theorem klein_frontier_actualTruncatedCell :
    klein '' frontier (actualTruncatedCell Γ o δ) =
      frontier (klein '' actualTruncatedCell Γ o δ) := by
  let L := actualTruncatedCell Γ o δ
  have hc : IsClosed (klein '' L) :=
    ((isCompact_actualTruncatedCell Γ hf o δ hδ).image continuous_klein).isClosed
  have hp : klein ⁻¹' (klein '' L) = L := klein_injective.preimage_image L
  have he : klein ⁻¹' frontier (klein '' L) = frontier L := by
    rw [isOpenMap_klein_actual.preimage_frontier_eq_frontier_preimage continuous_klein, hp]
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ klein ⁻¹' frontier (klein '' L)
    rw [he]
    exact hz
  · intro w hw
    obtain ⟨z, _, rfl⟩ := (frontier_subset_iff_isClosed.mpr hc) hw
    refine ⟨z, ?_, rfl⟩
    change z ∈ frontier L
    rw [← he]
    exact hw

/-- An actual circle map onto the actual ambient Klein frontier, not a surrogate polygon. -/
def actualKleinFrontierCircle : C(sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z => klein ((actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe)
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)),
    continuous_klein.comp (continuous_subtype_val.comp
      ((actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut γ hprim hform hδe).continuous.comp
          (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous))⟩

theorem actualKleinFrontierCircle_injective : Function.Injective
    (actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe) := by
  exact klein_injective.comp (Subtype.val_injective.comp
    ((actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe).injective.comp
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective))

theorem range_actualKleinFrontierCircle :
    range (actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe) = frontier (klein '' actualTruncatedCell Γ o δ) := by
  rw [← klein_frontier_actualTruncatedCell Γ o δ hδ hf]
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ((actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe) _).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := (actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe).surjective ⟨z, hz⟩
    refine ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) t, ?_⟩
    simp only [actualKleinFrontierCircle, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply,
      ht]

theorem actualKleinFrontierCircle_closedEmbedding : Topology.IsClosedEmbedding
    (actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe) :=
  (actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
    γ hprim hform hδe).continuous.isClosedEmbedding
      (actualKleinFrontierCircle_injective Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj
        hcut γ hprim hform hδe)

include hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe in
/-- The real ambient frontier is a Jordan curve in the existing proved planar theory. -/
theorem actualTruncatedKleinFrontier_isJordanCurve : Schoenflies.IsJordanCurve
    (frontier (complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ))) := by
  let f := actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
    γ hprim hform hδe
  let g : C(sphere (0 : ℂ) 1, Schoenflies.Plane) :=
    ⟨complexPlaneHomeomorph ∘ f, complexPlaneHomeomorph.continuous.comp f.continuous⟩
  have hg : Function.Injective g := complexPlaneHomeomorph.injective.comp
    (actualKleinFrontierCircle_injective Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj
      hcut γ hprim hform hδe)
  have hr : range g = frontier (complexPlaneHomeomorph ''
      (klein '' actualTruncatedCell Γ o δ)) := by
    rw [← Homeomorph.image_frontier, ← range_actualKleinFrontierCircle Γ o F hD P q δ hq hδ
      hf hpole hhigh havoid hdisj hcut γ hprim hform hδe, ← range_comp]
    rfl
  exact hr ▸ isJordanCurve_range g hg

include havoid hcut in
/-- The actual original center survives STRICTLY inside every cap cut and remains
an interior point of the actual truncated cell. This also handles the no-ideal branch. -/
theorem center_mem_interior_actualTruncatedCell : o ∈ interior (actualTruncatedCell Γ o δ) := by
  classical
  let U : Set ℍ := interior (dirichletCell Γ o) ∩ ⋂ i : ActualIdealIndex Γ o F hD,
    {z | ((P i)⁻¹ • z).im < actualHorocycleHeight (q i) δ}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt (UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹)) continuous_const)
  have hoU : o ∈ U := by
    refine ⟨center_mem_interior_dirichletCell Γ o, mem_iInter.mpr fun i => ?_⟩
    change ((P i)⁻¹ • o).im < actualHorocycleHeight (q i) δ
    by_contra hi
    have hc : klein o ∈ actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) :=
      subset_closure ⟨o, le_of_not_gt hi, rfl⟩
    exact disjoint_left.mp (havoid i) hc (Or.inl (Or.inl (mem_singleton (klein o))))
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hU.mem_nhds hoU)
  intro z hz
  rw [hcut]
  refine ⟨interior_subset hz.1, ?_⟩
  simpa only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] using
    fun i => (mem_iInter.mp hz.2 i).le

include hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe in
/-- The actual deep-core lift in its actual Klein chart is EXACTLY the bounded closed
Jordan fill. This is a geometric equality, not a replacement carrier or CW claim. -/
theorem actualTruncatedCell_eq_jordan_closed_fill :
    complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ) =
      frontier (complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ)) ∪
      Schoenflies.inside (frontier (complexPlaneHomeomorph ''
        (klein '' actualTruncatedCell Γ o δ))) := by
  apply compact_eq_jordan_closed_fill
  · exact ((isCompact_actualTruncatedCell Γ hf o δ hδ).image continuous_klein).image
      complexPlaneHomeomorph.continuous
  · have ho := center_mem_interior_actualTruncatedCell Γ o F hD P q δ havoid hcut
    have hk : klein o ∈ interior (klein '' actualTruncatedCell Γ o δ) :=
      isOpenMap_klein_actual.image_interior_subset (actualTruncatedCell Γ o δ) ⟨o, ho, rfl⟩
    rw [← Homeomorph.image_interior]
    exact ⟨complexPlaneHomeomorph (klein o), klein o, hk, rfl⟩
  · exact actualTruncatedKleinFrontier_isJordanCurve Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe

include F hD hf in
/-- On the same actual original Γ/o/F, arbitrarily small positive depths have a genuine
circle frontier and the actual bounded Jordan closed fill. All cap/frame facts used above
are constructed from the original normal assumptions. -/
theorem exists_actual_truncated_jordan_fill
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < depthBound ∧ δ < 1 / 8 ∧
      IsCompact (actualTruncatedCell Γ o δ) ∧
      o ∈ interior (actualTruncatedCell Γ o δ) ∧
      Nonempty (AddCircle (1 : ℝ) ≃ₜ frontier (actualTruncatedCell Γ o δ)) ∧
      (∃ f : C(sphere (0 : ℂ) 1, ℂ), Function.Injective f ∧
        range f = frontier (klein '' actualTruncatedCell Γ o δ)) ∧
      Schoenflies.IsJordanCurve
        (frontier (complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ))) ∧
      complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ) =
        frontier (complexPlaneHomeomorph '' (klein '' actualTruncatedCell Γ o δ)) ∪
        Schoenflies.inside (frontier (complexPlaneHomeomorph ''
          (klein '' actualTruncatedCell Γ o δ))) := by
  classical
  obtain ⟨γ, P, q, hdata⟩ := exists_actual_ideal_frame_family Γ hf o ho F hD
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hdata i).1).1
  have hq (i) := (hdata i).2.1
  have hform (i) := (hdata i).2.2.1
  have hpole (i) := (hdata i).2.2.2
  obtain ⟨δ, hδ, hδB, hδe, hcut, hhigh, havoid, hdisj⟩ :=
    exists_exact_ideal_truncation_depth Γ hf o ho F hD γ P q hprim hq hform hpole depthBound hBound
  refine ⟨δ, hδ, hδB, hδe, isCompact_actualTruncatedCell Γ hf o δ hδ,
    center_mem_interior_actualTruncatedCell Γ o F hD P q δ havoid hcut,
    ⟨actualTruncatedFrontierHomeomorph Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe⟩, ?_, ?_, ?_⟩
  · exact ⟨actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe,
      actualKleinFrontierCircle_injective Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        γ hprim hform hδe,
      range_actualKleinFrontierCircle Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        γ hprim hform hδe⟩
  · exact actualTruncatedKleinFrontier_isJordanCurve Γ o F hD P q δ hq hδ hf hpole hhigh havoid
      hdisj hcut γ hprim hform hδe
  · exact actualTruncatedCell_eq_jordan_closed_fill Γ o F hD P q δ hq hδ hf hpole hhigh havoid
      hdisj hcut γ hprim hform hδe

end WP.Geometry.HyperbolicDirichlet
