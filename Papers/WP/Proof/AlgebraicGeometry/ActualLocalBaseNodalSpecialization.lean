import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedFibreSmooth

/-! Nodal field fibres of a proper flat family detected on the closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open PencilGrad

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} (p : X ⟶ pt R)
    [Flat p] [LocallyOfFinitePresentation p]
local notation "κ" => ResidueField R
local notation "ι" => Spec.map (CommRingCat.ofHom (residue R))

theorem closed_nodal_chart (hn : AtWorstNodal (pullback.snd p ι))
    (x : X) (hx : p x = closedPoint R) : x ∈ nodalChartLocus p := by
  let : IsClosedImmersion (ι) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ι) (g := p) (closedPoint κ) x ((comap_closedPoint (residue R)).trans hx.symm)
  have h := atWorstNodal_transport (pullbackSymmetry p ι) _
    (pullbackSymmetry_hom_comp_fst p ι) hn
  rcases h z with hs|hnode
  · have hs' := closed_smooth p ι z hs
    rw [hz] at hs'
    obtain ⟨A,j,v,hv,hj,hd⟩ :=
      actualSmoothRelativeDimensionOne_neighbourhood_of_fibre p ι x z hz hs' hs
    refine ⟨_,j,v,hv,inferInstance,?_⟩
    intro L _ r
    let : SmoothOfRelativeDimension 1 (pullback.snd (j ≫ p) r) :=
      MorphismProperty.pullback_snd (j ≫ p) r hd
    exact atWorstNodal_of_smooth _
  obtain ⟨B,_,_,a,Z,v,j,n,hB,hj,he,hv,hp⟩ :=
    relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase p (maximalIdeal R) z
      (Classical.choice hnode)
  refine ⟨Z,j,v,hv.trans hz,hj,?_⟩
  rw [hp,← Category.assoc]
  intro L _ r
  apply actualNodalProjection_compEtaleBase _ _ _ r
  intro M _ d
  apply actualNodalFieldFibres_precompEtale _ n _ d
  intro N _ y
  rw [← Spec.map_preimage y]
  exact NodeTensor.chartGround_fieldFibre_atWorstNodal a (Spec.preimage y).hom

theorem all_nodal_of_closed [IsProper p] (hn : AtWorstNodal (pullback.snd p ι)) :
    HasActualNodalFieldFibres p := by
  let U := actualProperFibreContainedOpen p (nodalChartLocus p)
  have h : closedPoint R ∈ U :=
    (mem_actualProperFibreContainedOpen p _ _).mpr (closed_nodal_chart p hn)
  apply actualNodalFieldFibres_of_pointwiseEtaleCharts
  intro x
  exact (mem_actualProperFibreContainedOpen p _ _).mp
    ((specializes_closedPoint (p x)).mem_open U.isOpen h) x rfl
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
