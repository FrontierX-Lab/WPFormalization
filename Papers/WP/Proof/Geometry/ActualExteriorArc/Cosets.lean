import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Components
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! OWN consequences for a genuine complementary geodesic arc, before any
first-collision existence theorem. Returning arcs change the actual core
stabilizer coset. Parabolic ambient loops are deliberately not excluded. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ExteriorArc
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

lemma geodesic_avoiding_core_endpoint {C : Set ℍ} (hC : GeodesicallyConvex C)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hell : 0<ell)
    (hstart : a 0∈C) (havoid : ∀ t∈Ioo 0 ell,a t∉C) : a ell∉C := by
  intro hend
  have hmid : ell/2∈uIcc (0:ℝ) ell := by
    rw [uIcc_of_le hell.le]
    constructor <;> linarith
  exact havoid (ell/2) (by constructor <;> linarith) (hC a ha 0 ell hstart hend (ell/2) hmid)

variable (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]

theorem returning_exterior_arc_deck_outside_piece
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hell : 0<ell)
    (hstart : a 0∈frontier (FiniteCut.pieceDomain Δ F z))
    (δ : Δ) (hend : a ell∈(fun x : ℍ => δ • x) '' frontier (FiniteCut.pieceDomain Δ F z))
    (havoid : ∀ t∈Ioo 0 ell,a t∉FiniteCut.pieceDomain Δ F z) :
    (δ:SL(2,ℝ))∉FiniteCut.pieceGroup Δ F z := by
  intro hδ
  have hs : a 0∈FiniteCut.pieceDomain Δ F z :=
    (FiniteCut.pieceDomain_closed Δ F z).closure_subset (frontier_subset_closure hstart)
  have he : a ell∈FiniteCut.pieceDomain Δ F z := by
    obtain ⟨x,hx,heqpoint⟩ := hend
    rw [←heqpoint]
    have hxC : x∈FiniteCut.pieceDomain Δ F z :=
      (FiniteCut.pieceDomain_closed Δ F z).closure_subset (frontier_subset_closure hx)
    exact FiniteCut.pieceDomain_invariant Δ F z ⟨δ.val,hδ⟩ x hxC
  exact geodesic_avoiding_core_endpoint (FiniteCut.pieceDomain_geodesicallyConvex Δ F z)
    a ha ell hell hs havoid he

theorem exterior_arc_changes_true_lift_component
    (F : Finset (Classes.Primitive Δ)) (z w : ℍ)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hell : 0<ell)
    (hstart : a 0∈frontier (FiniteCut.pieceDomain Δ F z))
    (δ : Δ) (hend : a ell∈(fun x : ℍ => δ • x) '' frontier (FiniteCut.pieceDomain Δ F w))
    (havoid : ∀ t∈Ioo 0 ell,a t∉FiniteCut.pieceDomain Δ F z) :
    (fun x : ℍ => δ • x) '' FiniteCut.cutComponent Δ F w ≠ FiniteCut.cutComponent Δ F z := by
  intro heq
  have hclosure : (fun x : ℍ => δ • x) '' FiniteCut.pieceDomain Δ F w=
      FiniteCut.pieceDomain Δ F z := by
    change (Homeomorph.smul (δ:SL(2,ℝ))) '' closure (FiniteCut.cutComponent Δ F w)=_
    rw [(Homeomorph.smul (δ:SL(2,ℝ))).image_closure]
    exact congrArg closure heq
  have hs : a 0∈FiniteCut.pieceDomain Δ F z :=
    (FiniteCut.pieceDomain_closed Δ F z).closure_subset (frontier_subset_closure hstart)
  have he : a ell∈FiniteCut.pieceDomain Δ F z := by
    rw [←hclosure]
    obtain ⟨x,hx,heqpoint⟩ := hend
    rw [←heqpoint]
    exact ⟨x,(FiniteCut.pieceDomain_closed Δ F w).closure_subset
      (frontier_subset_closure hx),rfl⟩
  exact geodesic_avoiding_core_endpoint (FiniteCut.pieceDomain_geodesicallyConvex Δ F z)
    a ha ell hell hs havoid he

end WP.V5.Stage1.ExteriorArc
