import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLocalChartPointLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericGenus

/-! Avoiding the closed complement of a dense open along a quasi-finite coordinate map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open TopologicalSpace _root_.Topology

variable {B Y : Scheme.{0}} [NoetherianSpace B] [IrreducibleSpace Y]
    (f : B ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    (U : B.Opens) (hU : Dense (U : Set B))

omit [NoetherianSpace B] [IrreducibleSpace Y] in
private theorem fibre_generalization {x z : B} (hz : z ⤳ x) (he : f z = f x) : z = x := by
  have ho := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (f.quasiFiniteAt x)
  rw [← (f.fiberHomeo (f x)).isOpen_image] at ho
  simp only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply] at ho
  obtain ⟨W,hW,hw⟩ := isOpen_induced_iff.mp ho
  let p : f ⁻¹' {f x} := ⟨x,rfl⟩
  let q : f ⁻¹' {f x} := ⟨z,he⟩
  have hx : x ∈ W := by
    change p ∈ Subtype.val ⁻¹' W
    rw [hw]
    exact Set.mem_singleton _
  have hq : q ∈ Subtype.val ⁻¹' W := hz.mem_open hW hx
  rw [hw] at hq
  exact congrArg Subtype.val (show q = p from hq)

include hU in
theorem generic_fibre_subset {x : B} (hx : f x = genericPoint Y) : x ∈ U := by
  let Z := irreducibleComponent x
  have hir : IsIrreducible Z := isIrreducible_irreducibleComponent
  let z := hir.genericPoint
  have hz : IsGenericPoint z Z := hir.isGenericPoint_genericPoint isClosed_irreducibleComponent
  have hs := hz.specializes (show x ∈ Z from mem_irreducibleComponent)
  have he : f z = f x :=
    ((hs.map f.continuous).antisymm (hx.symm ▸ genericPoint_specializes (f z))).eq
  obtain ⟨W,hW,hn,hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    Z (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨u,hu,huw⟩ := hU.exists_mem_open hW hn
  exact fibre_generalization f hs he ▸ (hz.specializes (hsub huw)).mem_open U.isOpen hu

include hU in
theorem open_under_dense [QuasiCompact f] [LocallyOfFinitePresentation f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] :
    ∃ V : Set Y, IsOpen V ∧ (genericPoint Y) ∈ V ∧ f ⁻¹' V ⊆ U := by
  have hC : IsConstructible (U : Set B) :=
    (NoetherianSpace.isCompact (U : Set B)).isConstructible U.isOpen
  have hh : genericPoint Y ∈ (f '' (U : Set B)ᶜ)ᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (generic_fibre_subset f U hU he)
  obtain ⟨V,ho,hv,he⟩ := exists_actualOpen_of_mem_constructible_at_generic
    (genericPoint Y) (fun _ ho ⟨x,hx⟩ => (genericPoint_specializes x).mem_open ho hx)
    _ (f.isConstructible_image hC.compl).compl hh
  exact ⟨V,ho,hv,fun x hx => Classical.byContradiction fun hu => he hx ⟨x,hu,rfl⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
