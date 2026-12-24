import Papers.WP.Proof.Local.AnnularHull.CutLines

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.AnnularHull
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.BoundaryWords WP.V5.Local.CoreCover
open WP.External.ShortSupportingPieceGeometry

lemma normalizedLine_interior_empty (P : SL(2,ℝ)) : interior (range (conjugateAxis P))=∅ := by
  have he : range axis=UpperHalfPlane.re ⁻¹' ({0} : Set ℝ) := by
    ext z
    exact mem_range_axis_iff z
  have h0 : interior (range axis)=∅ := by
    rw [he,←UpperHalfPlane.isOpenMap_re.preimage_interior_eq_interior_preimage UpperHalfPlane.continuous_re]
    simp only [interior_singleton,preimage_empty]
  let e : ℍ ≃ᵢ ℍ := {
    toEquiv := {
      toFun := fun z => P • z
      invFun := fun z => P⁻¹ • z
      left_inv := inv_smul_smul P
      right_inv := smul_inv_smul P }
    isometry_toFun := isometry_smul ℍ P }
  have hE : range (conjugateAxis P)=e '' range axis := by
    rw [←range_comp]
    rfl
  rw [hE]
  have ht : e '' interior (range axis)=interior (e '' range axis) := e.toHomeomorph.image_interior _
  rw [←ht,h0,image_empty]

/-- Actual preconnected simple-cut lifts have hull with empty interior.
This rules out an annular graph filling any genuine two-dimensional core. -/
theorem preconnected_cut_hull_interior_empty (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ] (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (A : Set ℍ) (hA : A ⊆ upstairsCut Delta F)
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    interior (closedGeodesicHull A)=∅ := by
  obtain ⟨c,_hc,gamma,hLine⟩ := preconnected_cut_subset_line Delta F hs hd A hA hConnected hNonempty
  have hSub : closedGeodesicHull A ⊆ axisLift Delta c gamma :=
    hull_minimal A _ (axisLift_closed Delta c gamma)
      (by rw [axisLift_eq_normalized]; exact normalizedLine_geodesicallyConvex _) hLine
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hi := interior_mono hSub hx
  rw [axisLift_eq_normalized,normalizedLine_interior_empty] at hi
  exact hi

end WP.V5.Local.AnnularHull
