import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryEmbedding
import Papers.WP.Proof.Critical.ActualPantsLeafTopology
import Papers.WP.Proof.Critical.ActualPantsCatalogPartition
import Papers.WP.Proof.Critical.PantsClusterSupportIdentification

/-! Source-facing consequences for the ORIGINAL A/T/AC/Cuts. A genuine
pants leaf supplies its unique formal boundary internally; complete carrier
embedding and disjoint closed images are conclusions, not new source fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.CutNeighborhood
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.RandomGeometry
open WP.Critical.PantsCluster
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)

lemma actual_pants_leaf_point_injective (e : Fin k) (c : Fin (T.cut o).components)
    (h : PantsLeafData (T.cut o) e c) :
    Function.Injective ((Cuts.cut o X κ hκ).piece c).point :=
  intrinsic_point_injective_of_one_boundary ((Cuts.cut o X κ hκ).piece c)
    (Cuts.region o X κ hκ c) (actual_pants_leaf_one_boundary A T AC Cuts o X κ hκ e c h)

lemma actual_cut_piece_range_closed (c : Fin (T.cut o).components) :
    IsClosed (range ((Cuts.cut o X κ hκ).piece c).point) := by
  rw [intrinsic_point_range_eq_closure_interior ((Cuts.cut o X κ hκ).piece c)
    (Cuts.region o X κ hκ c)]
  exact isClosed_closure

lemma actual_leaf_boundary_image_eq_waist
    (leaf : Fin k → Fin (T.cut o).components)
    (hleaf : ∀ e,PantsLeafData (T.cut o) e (leaf e)) (e : Fin k) :
    ((Cuts.cut o X κ hκ).piece (leaf e)).point ''
        intrinsicBoundary ((Cuts.cut o X κ hκ).piece (leaf e)).model =
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (κ e)) := by
  let Q := (Cuts.cut o X κ hκ).piece (leaf e)
  have hb : Q.model.boundaries=1 := actual_pants_leaf_one_boundary A T AC Cuts o X κ hκ e (leaf e) (hleaf e)
  let j : Fin Q.model.boundaries := ⟨0,by omega⟩
  rw [intrinsic_boundary_image_eq_frontier Q (Cuts.region o X κ hκ (leaf e)),
    intrinsic_single_boundary_frontier Q (Cuts.region o X κ hκ (leaf e)) hb j,
    (Cuts.cut o X κ hκ).boundary_eq]
  rw [actual_pants_leaf_boundary_edge A T X (Cuts.cut o X κ hκ) leaf hleaf]

lemma actual_pants_leaf_closed_ranges_disjoint
    (leaf : Fin k → Fin (T.cut o).components)
    (hleaf : ∀ e,PantsLeafData (T.cut o) e (leaf e)) :
    Pairwise (fun e f => Disjoint
      (range ((Cuts.cut o X κ hκ).piece (leaf e)).point)
      (range ((Cuts.cut o X κ hκ).piece (leaf f)).point)) := by
  intro e f hef
  let Q := (Cuts.cut o X κ hκ).piece (leaf e)
  let V := (Cuts.cut o X κ hκ).piece (leaf f)
  have hcd : leaf e≠leaf f := (pantsLeaf_injective (T.cut o) leaf hleaf).ne hef
  have hInt := cutComponent_interior_images_disjoint A (Cuts.cut o X κ hκ) (leaf e) (leaf f) hcd
  have hEe := actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf e
  have hEf := actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf f
  have hTrace := (AC.disjoint_iff g n X (κ e) (κ f) ((T.orbit_injective o X κ hκ).ne hef)).mp
    (T.orbit_disjoint o X κ hκ e f hef)
  have hQ : range Q.point=Q.point '' intrinsicInterior Q.model ∪
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (κ e)) := by
    rw [intrinsic_point_range_eq_closure_interior Q (Cuts.region o X κ hκ (leaf e)),
      closure_eq_self_union_frontier,←intrinsic_boundary_image_eq_frontier Q
        (Cuts.region o X κ hκ (leaf e)),hEe]
  have hV : range V.point=V.point '' intrinsicInterior V.model ∪
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (κ f)) := by
    rw [intrinsic_point_range_eq_closure_interior V (Cuts.region o X κ hκ (leaf f)),
      closure_eq_self_union_frontier,←intrinsic_boundary_image_eq_frontier V
        (Cuts.region o X κ hκ (leaf f)),hEf]
  change Disjoint (range Q.point) (range V.point)
  rw [hQ,hV]
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact Set.disjoint_left.mp hInt hp hq
  · exact (cutComponent_interior_subset_cutComplement A (Cuts.cut o X κ hκ) (leaf e) hp) f hq
  · exact (cutComponent_interior_subset_cutComplement A (Cuts.cut o X κ hκ) (leaf f) hq) e hp
  · exact Set.disjoint_left.mp hTrace hp hq

end WP.V5.Stage1.CutNeighborhood
