import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Target

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace WP.V5.Spectral.WaistComplement
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.Critical.PantsCluster
open WP.V5.Stage1.CyclicFaces

/-- The entire actual interior, not an arbitrary pants-shaped subset. -/
def actualInteriorHomeomorph (C : GenericPants.Chart.{u,v}) :
    GenericPants.openPantsDisk ≃ₜ intrinsicInterior C.model :=
  (GenericPants.openPantsDiskToSurface_isOpenEmbedding C).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (GenericPants.openPantsDiskToSurface_range C))

lemma waist_complement_eq_interior (C : GenericPants.Chart.{u,v}) :
    (C.model.curves.trace (C.boundary.curve C.waist))ᶜ=intrinsicInterior C.model := by
  rw [GenericPants.canonical_waist_trace_eq_boundary,intrinsic_interior_eq_compl_boundary]

lemma waist_component_eq_interior (C : GenericPants.Chart.{u,v})
    (p : C.model.surface.Point) (hp : p∈intrinsicInterior C.model) :
    curveComplementComponent C.model (C.boundary.curve C.waist) p=intrinsicInterior C.model := by
  unfold curveComplementComponent
  rw [waist_complement_eq_interior]
  apply Subset.antisymm (connectedComponentIn_subset _ _)
  exact (actual_pants_intrinsicInterior_preconnected C.model ⟨C.topology,C.topological_boundary⟩
    C.boundary C.boundaries C.waist).subset_connectedComponentIn hp Subset.rfl

lemma boundary_cylinder_impossible (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B)
    (gamma : B.curves.Primitive) (hcover : ∀i,B.curves.trace (R.curve i)⊆B.curves.trace gamma)
    (p : B.surface.Point) : ¬IsBoundaryFillingCylinder B R (curveComplementComponent B gamma p) := by
  rintro ⟨i,e,he⟩
  let z : WP.External.ShortLoopStraighteningGeometry.LoopCircle := Quot.mk _ 0
  let q := e (z,⟨0,by simp⟩)
  have hi : q.val∈B.curves.trace (R.curve i) := by
    rw [←he]
    exact ⟨z,rfl⟩
  have hnot : q.val∉B.curves.trace gamma := connectedComponentIn_subset _ _ q.property
  exact hnot (hcover i hi)

/-- Every hypothetical plane/cylinder branch would force the fixed standard
open two-punctured disk to have cyclic pi1. The only classic premise concerns
that fixed standard space; no actual filling conclusion is assumed. -/
theorem actual_waist_not_fullFilling (hfixed : FixedOpenPantsPi1Target)
    (C : GenericPants.Chart.{u,v}) :
    ¬FullFilling C.model C.boundary (C.boundary.curve C.waist) := by
  intro hf
  let x : GenericPants.openPantsDisk := ⟨0,by norm_num [GenericPants.openPantsDisk]⟩
  let q := actualInteriorHomeomorph C x
  have hp : q.val∉C.model.curves.trace (C.boundary.curve C.waist) := by
    have he := congrArg (fun t:Set C.model.surface.Point=>q.val∈t) (waist_complement_eq_interior C)
    exact he.mpr q.property
  have hc := waist_component_eq_interior C q.val q.property
  let e : GenericPants.openPantsDisk ≃ₜ
      curveComplementComponent C.model (C.boundary.curve C.waist) q.val :=
    (actualInteriorHomeomorph C).trans (Homeomorph.setCongr hc.symm)
  rcases hf q.val hp with hplane|hrest
  · obtain ⟨hplane⟩ := hplane
    have hcyc : IsCyclic (FundamentalGroup GenericPants.openPantsDisk x) :=
      cyclic_fundamentalGroup_of_homotopyEquiv (e.trans hplane).toHomotopyEquiv
        (fun _=>inferInstance) x
    exact hfixed x hcyc
  · rcases hrest with hboundary|hcus
    · apply boundary_cylinder_impossible C.model C.boundary (C.boundary.curve C.waist) ?_ q.val hboundary
      intro i
      rw [GenericPants.canonical_waist_trace_eq_boundary,←C.boundary.cover]
      exact subset_iUnion (fun j=>C.model.curves.trace (C.boundary.curve j)) i
    · obtain ⟨⟨hcylinder⟩,_⟩ := hcus
      have hcyc := cyclic_fundamentalGroup_of_homotopyEquiv
        (e.trans hcylinder.symm).toHomotopyEquiv cyclic_fundamentalGroup_open_cylinder x
      exact hfixed x hcyc

end WP.V5.Spectral.WaistComplement
