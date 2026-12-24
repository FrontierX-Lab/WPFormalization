import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryEmbedding
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! The point map of a cut piece with no loop at its vertex is injective
on its whole intrinsic completion, including all attachment circles. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Stage1.CutNeighborhood

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {o : T.Orbit g n r}
  {f : Fin r → H.Primitive g n X} (ho : T.orbitMem o X f)

/-- A piece with at most one incident half-edge per cut curve maps
injectively to the original surface, and its image is the closed piece. -/
theorem cut_piece_closed_carrier_injective (c : Fin (T.cut o).components)
    (hloop : ∀ e, ¬ ((T.cut o).edgeVertex (e, 0) = c ∧ (T.cut o).edgeVertex (e, 1) = c)) :
    let Q := (Cuts.cut o X f ho).piece c
    Function.Injective Q.point ∧ range Q.point = closure (Q.point '' intrinsicInterior Q.model) := by
  let R := Cuts.cut o X f ho
  let Q := R.piece c
  let D := Cuts.region o X f ho c
  let edge := fun j => (R.halfSideEquiv c j).val.1
  have hedge : Function.Injective edge := by
    intro i j he
    apply (R.halfSideEquiv c).injective
    apply Subtype.ext
    have hside : (R.halfSideEquiv c i).val.2 = (R.halfSideEquiv c j).val.2 := by
      have hi := (R.halfSideEquiv c i).property
      have hj := (R.halfSideEquiv c j).property
      change (T.cut o).edgeVertex
        (edge i, (R.halfSideEquiv c i).val.2) = c at hi
      change (T.cut o).edgeVertex
        (edge j, (R.halfSideEquiv c j).val.2) = c at hj
      rw [← he] at hj
      generalize (R.halfSideEquiv c i).val.2 = a at hi ⊢
      generalize (R.halfSideEquiv c j).val.2 = b at hj ⊢
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hloop (edge i) ⟨hi, hj⟩).elim
      · exact (hloop (edge i) ⟨hj, hi⟩).elim
      · rfl
    exact Prod.ext he hside
  have hboundary : InjOn Q.point (intrinsicBoundary Q.model) := by
    intro x hx y hy he
    rw [← Q.boundary.cover] at hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hij : i = j := by
      by_contra hne
      have hej := hedge.ne hne
      have hdis := (AC.disjoint_iff g n X (f (edge i)) (f (edge j))
        ((T.orbit_injective o X f ho).ne hej)).mp (T.orbit_disjoint o X f ho _ _ hej)
      have hx' := mem_image_of_mem Q.point hi
      have hy' := mem_image_of_mem Q.point hj
      rw [← WP.Critical.PantsCluster.intrinsicPiece_trace_projection, R.boundary_eq c i] at hx'
      rw [← WP.Critical.PantsCluster.intrinsicPiece_trace_projection, R.boundary_eq c j] at hy'
      exact Set.disjoint_left.mp hdis hx' (he.symm ▸ hy')
    subst j
    exact intrinsic_point_injOn_trace Q _ (Q.boundary_simple i) hi hj he
  refine ⟨?_, intrinsic_point_range_eq_closure_interior Q D⟩
  intro x y he
  have hparts (p : Q.model.surface.Point) :
      p ∈ intrinsicInterior Q.model ∨ p ∈ intrinsicBoundary Q.model := by
    have hp : p ∈ intrinsicInterior Q.model ∪ intrinsicBoundary Q.model := by
      rw [WP.Critical.PantsCluster.intrinsic_interior_union_boundary]
      trivial
    exact hp
  have hmixed {p q : Q.model.surface.Point} (hp : p ∈ intrinsicInterior Q.model)
      (hq : q ∈ intrinsicBoundary Q.model) (hpq : Q.point p = Q.point q) : False :=
    (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Q.image_open).symm)
      ⟨p, hp, hpq⟩ (intrinsic_boundary_image_subset_frontier Q D ⟨q, hq, rfl⟩)
  rcases hparts x with hx | hx <;> rcases hparts y with hy | hy
  · exact Q.interior_injective hx hy he
  · exact (hmixed hx hy he).elim
  · exact (hmixed hy hx he.symm).elim
  · exact hboundary hx hy he

/-- The planar pruning interfaces have no loops at any vertex. Thus the
closed genus-bearing root preserves distinct attachment points. -/
theorem planar_cut_piece_closed_carrier_injective (c : Fin (T.cut o).components)
    (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U) :
    let Q := (Cuts.cut o X f ho).piece c
    Function.Injective Q.point ∧ range Q.point = closure (Q.point '' intrinsicInterior Q.model) :=
  cut_piece_closed_carrier_injective A T AC Cuts ho c fun e h =>
    endpoints_ne (T.cut o) hcuts e (h.1.trans h.2.symm)

end WP.V5.EndpointCuts
