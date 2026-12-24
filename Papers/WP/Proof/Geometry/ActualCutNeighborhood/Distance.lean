import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Collision

/-! Exact metric consequences of a covering collision. No topological arc or
bad count is inferred from this inequality alone. All points belong to the
literal actual closed core lifts, with the original ambient deck retained. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem tube_collision_core_points
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (E : Finset (Classes.Primitive Δ)) (w : ℍ) (hw : w∈FiniteCut.cutOpen Δ E)
    (δ : Δ) (x : ℍ) (R S : ℝ)
    (hx : Metric.infDist x (FiniteCut.pieceDomain Δ F z)<R)
    (hy : Metric.infDist (δ • x) (FiniteCut.pieceDomain Δ E w)<S) :
    ∃ a∈FiniteCut.pieceDomain Δ F z, ∃ b∈FiniteCut.pieceDomain Δ E w,
      dist (δ • a) b<R+S := by
  have hC : (FiniteCut.pieceDomain Δ F z).Nonempty :=
    ⟨z,subset_closure (FiniteCut.mem_cutComponent Δ F z hz)⟩
  have hD : (FiniteCut.pieceDomain Δ E w).Nonempty :=
    ⟨w,subset_closure (FiniteCut.mem_cutComponent Δ E w hw)⟩
  obtain ⟨a,ha,hxa⟩ := (Metric.infDist_lt_iff hC).mp hx
  obtain ⟨b,hb,hxb⟩ := (Metric.infDist_lt_iff hD).mp hy
  refine ⟨a,ha,b,hb,?_⟩
  calc
    dist (δ • a) b ≤ dist (δ • a) (δ • x)+dist (δ • x) b := dist_triangle _ _ _
    _ = dist x a+dist (δ • x) b := by
      rw [(OrbitSurface.isometry_action Δ δ).dist_eq,dist_comm a x]
    _ < R+S := add_lt_add hxa hxb

theorem noninjective_neighborhood_core_points
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (R : ℝ) (hfail : ¬InjOn (FiniteCut.ambientMap Δ F z) (coreNeighborhood Δ F z R)) :
    ∃ (δ : Δ), (δ:SL(2,ℝ))∉FiniteCut.pieceGroup Δ F z ∧
      ∃ a∈FiniteCut.pieceDomain Δ F z, ∃ b∈FiniteCut.pieceDomain Δ F z,
        dist (δ • a) b<2*R := by
  obtain ⟨δ,x,hδ,hx,hy⟩ := (not_injOn_iff_deck_collision Δ F z hz R).mp hfail
  obtain ⟨a,ha,b,hb,hab⟩ := tube_collision_core_points Δ F z hz F z hz δ x R R hx hy
  exact ⟨δ,hδ,a,ha,b,hb,by linarith⟩

omit [IsCancelSMul Δ ℍ] in
theorem intersecting_neighborhood_core_points
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (E : Finset (Classes.Primitive Δ)) (w : ℍ) (hw : w∈FiniteCut.cutOpen Δ E)
    (R S : ℝ) (hfail : ¬Disjoint
      (FiniteCut.ambientMap Δ F z '' coreNeighborhood Δ F z R)
      (FiniteCut.ambientMap Δ E w '' coreNeighborhood Δ E w S)) :
    ∃ (δ : Δ), ∃ a∈FiniteCut.pieceDomain Δ F z, ∃ b∈FiniteCut.pieceDomain Δ E w,
      dist (δ • a) b<R+S := by
  obtain ⟨δ,x,hx,hy⟩ := (not_disjoint_images_iff_deck_collision Δ F z hz E w hw R S).mp hfail
  obtain ⟨a,ha,b,hb,hab⟩ := tube_collision_core_points Δ F z hz E w hw δ x R S hx hy
  exact ⟨δ,a,ha,b,hb,hab⟩

end WP.V5.Stage1.CutNeighborhood
