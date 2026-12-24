import Papers.WP.Proof.Local.ActualSlot.Frontier
import Papers.WP.Proof.Local.CutSlot.MirzakhaniCut

noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Local.ActualSlot
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {T : MulticurveTopology.{u,v,w,z} G H}
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)

include AC

/-- Actual star incidence, derived from physical frontier semantics and the
same ambient primitive catalogue. No star property is put in a source field. -/
theorem cut_edges_touch_component {g n r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (curves : Fin r → H.Primitive g n X)
    (ho : T.orbitMem o X curves) (C : CutComponentRealization A T o X curves ho)
    (c : Fin (T.cut o).components)
    (Q : IntrinsicPiece (A.model g n X)) (RQ : IntrinsicRegionData (A.model g n X) Q)
    (RC : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hImage : Q.point '' intrinsicInterior Q.model=
      (C.piece c).point '' intrinsicInterior (C.piece c).model)
    (hCover : ∀ e, ∃ j : Fin Q.model.boundaries,
      Q.primitiveProjection (Q.boundary.curve j)=A.primitiveEquiv g n X (curves e)) :
    ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c := by
  have hd : ∀ e f : Fin r, e ≠ f → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (curves e)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (curves f))) := by
    intro e f hef
    exact (AC.disjoint_iff g n X _ _ ((T.orbit_injective o X curves ho).ne hef)).mp
      (T.orbit_disjoint o X curves ho e f hef)
  have hs := boundary_edge_surjective Q (C.piece c) RQ RC hImage
    (fun e => A.primitiveEquiv g n X (curves e)) hd hCover
    (fun j => (C.halfSideEquiv c j).val.1) (C.boundary_eq c)
  intro e
  obtain ⟨j,hj⟩ := hs e
  exact ⟨(C.halfSideEquiv c j).val.2, hj ▸ (C.halfSideEquiv c j).property⟩

end WP.V5.Local.ActualSlot
