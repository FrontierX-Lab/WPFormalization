import Papers.WP.Proof.Geometry.ActualCutNeighborhood.FiniteFamily
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.SimpleAxis
import Papers.WP.Proof.Critical.PantsClusterEmbedding
import Papers.WP.Proof.Critical.PantsClusterDomain
import Papers.WP.Proof.External.ShortIntrinsicRegionGeometry

/-! The ORIGINAL full one-boundary intrinsic piece embeds on its whole
carrier, with the actual phase/reversal and physical period preserved.
This theorem says nothing of ambient restricted distance or multiple slots. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Stage1.CutNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.Critical.PantsCluster
open WP.Critical.ShortConfiguration WP.V5.Stage1.CollarLifted

lemma intrinsic_point_injOn_trace {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (γ : Q.model.curves.Primitive)
    (hsimple : SimpleTrace B (Q.primitiveProjection γ)) :
    InjOn Q.point (Q.model.curves.trace γ) := by
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ _ ⟨_,⟨t,rfl⟩,rfl⟩ he
  obtain ⟨phase,reverse,hm⟩ := Q.axis_map γ
  have hp := curveParam_periodic Q.model γ
  cases reverse with
  | false =>
    have he' : curveParam B (Q.primitiveProjection γ) (phase+s)=
        curveParam B (Q.primitiveProjection γ) (phase+t) :=
      (hm s).symm.trans (he.trans (hm t))
    obtain ⟨n,hn⟩ := simple_parameter_eq_shift B (Q.primitiveProjection γ) hsimple _ _ he'
    rw [Q.length_preserved γ] at hn
    have hst : s=t+(n:ℝ)*Q.model.curves.length γ := by linarith
    change curveParam Q.model γ s=curveParam Q.model γ t
    rw [hst]
    exact (hp.int_mul n) t
  | true =>
    have he' : curveParam B (Q.primitiveProjection γ) (phase-s)=
        curveParam B (Q.primitiveProjection γ) (phase-t) :=
      (hm s).symm.trans (he.trans (hm t))
    obtain ⟨n,hn⟩ := simple_parameter_eq_shift B (Q.primitiveProjection γ) hsimple _ _ he'
    rw [Q.length_preserved γ] at hn
    have hst : s=t-(n:ℝ)*Q.model.curves.length γ := by linarith
    change curveParam Q.model γ s=curveParam Q.model γ t
    rw [hst]
    exact hp.sub_int_mul_eq n

lemma intrinsic_point_injOn_boundary_of_one {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (hb : Q.model.boundaries=1) :
    InjOn Q.point (intrinsicBoundary Q.model) := by
  let j : Fin Q.model.boundaries := ⟨0,by omega⟩
  have hcover : intrinsicBoundary Q.model=Q.model.curves.trace (Q.boundary.curve j) := by
    rw [←Q.boundary.cover]
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hij : i=j := Fin.ext (by have := i.isLt; dsimp [j]; omega)
      exact hij ▸ hi
    · intro x hx
      exact mem_iUnion.mpr ⟨j,hx⟩
  rw [hcover]
  exact intrinsic_point_injOn_trace Q (Q.boundary.curve j) (Q.boundary_simple j)

lemma intrinsic_boundary_image_subset_frontier {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q) :
    Q.point '' intrinsicBoundary Q.model ⊆ frontier (Q.point '' intrinsicInterior Q.model) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [←Q.boundary.cover] at hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  rw [D.frontier_image]
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  rw [intrinsicPiece_trace_projection Q]
  exact ⟨x,hj,rfl⟩


lemma intrinsic_boundary_image_eq_frontier {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q) :
    Q.point '' intrinsicBoundary Q.model=frontier (Q.point '' intrinsicInterior Q.model) := by
  apply (intrinsic_boundary_image_subset_frontier Q D).antisymm
  intro p hp
  rw [D.frontier_image] at hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  rw [intrinsicPiece_trace_projection Q] at hj
  obtain ⟨x,hx,rfl⟩ := hj
  refine ⟨x,?_,rfl⟩
  rw [←Q.boundary.cover]
  exact mem_iUnion.mpr ⟨j,hx⟩

lemma intrinsic_point_range_eq_closure_interior {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q) :
    range Q.point=closure (Q.point '' intrinsicInterior Q.model) := by
  calc
    range Q.point=Q.point '' univ := Set.image_univ.symm
    _ = Q.point '' (intrinsicInterior Q.model ∪ intrinsicBoundary Q.model) := by
      rw [intrinsic_interior_union_boundary]
    _ = Q.point '' intrinsicInterior Q.model ∪ Q.point '' intrinsicBoundary Q.model := image_union _ _ _
    _ = Q.point '' intrinsicInterior Q.model ∪ frontier (Q.point '' intrinsicInterior Q.model) := by
      rw [intrinsic_boundary_image_eq_frontier Q D]
    _ = _ := (closure_eq_self_union_frontier _).symm


theorem intrinsic_point_injective_of_one_boundary {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q) (hb : Q.model.boundaries=1) :
    Function.Injective Q.point := by
  intro x y he
  have hparts (p : Q.model.surface.Point) : p∈intrinsicInterior Q.model ∨ p∈intrinsicBoundary Q.model := by
    have h : p∈intrinsicInterior Q.model ∪ intrinsicBoundary Q.model := by
      rw [intrinsic_interior_union_boundary]
      exact mem_univ p
    exact h
  rcases hparts x with hx|hx
  · rcases hparts y with hy|hy
    · exact Q.interior_injective hx hy he
    · have hf := intrinsic_boundary_image_subset_frontier Q D ⟨y,hy,rfl⟩
      have hxi : Q.point y∈Q.point '' intrinsicInterior Q.model := ⟨x,hx,he⟩
      exact False.elim ((Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Q.image_open).symm) hxi hf)
  · rcases hparts y with hy|hy
    · have hf := intrinsic_boundary_image_subset_frontier Q D ⟨x,hx,rfl⟩
      have hyi : Q.point x∈Q.point '' intrinsicInterior Q.model := ⟨y,hy,he.symm⟩
      exact False.elim ((Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Q.image_open).symm) hyi hf)
    · exact intrinsic_point_injOn_boundary_of_one Q hb hx hy he

end WP.V5.Stage1.CutNeighborhood
