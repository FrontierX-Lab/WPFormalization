import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Components
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance

/-! A COMPLETE physical boundary system supplies all actual frontier lifts
and a compact quotient boundary, not merely a chosen axis subset. Boundary
labels live in the subgroup quotient and retain their formal multiplicity. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover

lemma primitive_boundary_trace_compact (Gamma : SurfaceGroup) (a : PSLAxis Gamma) :
    IsCompact (pslAxisTrace Gamma a) := by
  let f : ℝ → Representation.OrbitSurface Gamma := fun t => Representation.projection Gamma (a.axis t)
  have hp : Function.Periodic f a.period := by
    intro t
    dsimp [f]
    rw [←a.translates t]
    exact Representation.projection_smul Gamma a.deck (a.axis t)
  have he : pslAxisTrace Gamma a=f '' Icc 0 a.period := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      have hu := toIcoMod_mem_Ico' a.period_pos t
      exact ⟨toIcoMod a.period_pos 0 t,⟨hu.1,hu.2.le⟩,
        hp.sub_zsmul_eq (toIcoDiv a.period_pos 0 t)⟩
    · rintro _ ⟨t,_ht,rfl⟩
      exact ⟨a.axis t,⟨t,rfl⟩,rfl⟩
  rw [he]
  exact isCompact_Icc.image ((Representation.continuous_projection Gamma).comp a.isometry.continuous)

lemma one_boundary_projected_frontier (Gamma : SurfaceGroup) (B : BoundarySystem Gamma 1) :
    Representation.projection Gamma '' frontier (coreDomain Gamma.val.group)=
      pslAxisTrace Gamma (B.axis 0) := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨i,hi⟩ := B.trace_cover ⟨p,hp⟩
    have hi0 : i=0 := Subsingleton.elim _ _
    simpa only [hi0] using hi
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨(B.axis 0).axis t,B.frontier 0 ⟨t,rfl⟩,rfl⟩

lemma one_boundary_frontier_compact (Gamma : SurfaceGroup) (B : BoundarySystem Gamma 1) :
    IsCompact (Representation.projection Gamma '' frontier (coreDomain Gamma.val.group)) := by
  rw [one_boundary_projected_frontier Gamma B]
  exact primitive_boundary_trace_compact Gamma (B.axis 0)

lemma one_boundary_wall_orbit (Gamma : SurfaceGroup) (B : BoundarySystem Gamma 1) :
    frontier (coreDomain Gamma.val.group)=
      ⋃ δ : Deck Gamma, (fun x : ℍ => δ • x) '' range (B.axis 0).axis := by
  apply Set.Subset.antisymm
  · intro x hx
    have hq : Representation.projection Gamma x∈pslAxisTrace Gamma (B.axis 0) := by
      rw [←one_boundary_projected_frontier Gamma B]
      exact ⟨x,hx,rfl⟩
    obtain ⟨_,⟨t,rfl⟩,he⟩ := hq
    obtain ⟨δ,hδ⟩ := (Representation.projection_eq_iff Gamma ((B.axis 0).axis t) x).mp he
    exact mem_iUnion.mpr ⟨δ,(B.axis 0).axis t,⟨t,rfl⟩,hδ⟩
  · intro x hx
    obtain ⟨δ,y,⟨t,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    have he : (fun x : ℍ => (δ:PSL2) • x) '' frontier (coreDomain Gamma.val.group)=
        frontier (coreDomain Gamma.val.group) := by
      change (Homeomorph.smul (δ:PSL2)) '' frontier (coreDomain Gamma.val.group)=_
      rw [(Homeomorph.smul (δ:PSL2)).image_frontier]
      exact congrArg frontier (coreDomain_smul Gamma δ)
    exact he.subset ⟨(B.axis 0).axis t,B.frontier 0 ⟨t,rfl⟩,rfl⟩

end WP.V5.Stage1.CutNeighborhood
