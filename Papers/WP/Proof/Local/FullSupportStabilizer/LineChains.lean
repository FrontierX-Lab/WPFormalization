import Papers.WP.Proof.Local.FullSupportStabilizer.Criterion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FullSupportStabilizer
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Local.ClusterHulls
open WP.V5.Local.HullComponents WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

/-- A whole genuine lift line stays in the genuine connected graph component
through any of its points. No path-component dictionary is assumed. -/
theorem nativeLine_subset_component (Delta : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Delta)) {L : Set ℍ}
    (hL : L ∈ liftLines Delta F) {x : ℍ} (hx : x ∈ L) :
    L ⊆ connectedComponentIn (upstairsCut Delta F) x := by
  have hpre : IsPreconnected L := by
    obtain ⟨c,_hc,g,rfl⟩ := hL
    rw [axisLift,←range_comp]
    exact isPreconnected_range (((isometry_smul ℍ (g : SL(2,ℝ))).comp
      (Classes.representative Delta c).isometry).continuous)
  have hsub : L ⊆ upstairsCut Delta F := fun z hz =>
    (upstairsCut_eq_union Delta F).symm.subset (mem_iUnion₂.mpr ⟨L,hL,hz⟩)
  exact hpre.subset_connectedComponentIn hx hsub

/-- Actual connected-component equality is EXACTLY a finite line-intersection
chain. The index consists of genuine complete lift lines, including crossing
or nonsimple source classes; no simple/disjoint restriction is introduced. -/
theorem native_components_eq_iff_lineChain (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) {L K : Set ℍ}
    (hL : L ∈ liftLines Delta F) (hK : K ∈ liftLines Delta F)
    {x y : ℍ} (hx : x ∈ L) (hy : y ∈ K) :
    connectedComponentIn (upstairsCut Delta F) x = connectedComponentIn (upstairsCut Delta F) y ↔
      Relation.ReflTransGen (fun A B : Set ℍ => A ∈ liftLines Delta F ∧ B ∈ liftLines Delta F ∧
        (A ∩ B).Nonempty) L K := by
  constructor
  · intro heq
    have hLC : L ∈ nativeComponentLines Delta F x := ⟨hL,nativeLine_subset_component Delta F hL hx⟩
    have hKC : K ∈ nativeComponentLines Delta F x := by
      refine ⟨hK,?_⟩
      rw [heq]
      exact nativeLine_subset_component Delta F hK hy
    have hc := nativeComponentLines_intersectionConnected Delta F x L hLC K hKC
    exact Relation.ReflTransGen.mono (fun _ _ hab => ⟨hab.1.1,hab.2.1.1,hab.2.2⟩) L K hc
  · intro hchain
    have hreach : ∀ M : Set ℍ,
        Relation.ReflTransGen (fun A B : Set ℍ => A ∈ liftLines Delta F ∧ B ∈ liftLines Delta F ∧
          (A ∩ B).Nonempty) L M → M ⊆ connectedComponentIn (upstairsCut Delta F) x := by
      intro M h
      induction h with
      | refl => exact nativeLine_subset_component Delta F hL hx
      | @tail A B _hLA hAB ih =>
        obtain ⟨t,htA,htB⟩ := hAB.2.2
        have htC := ih htA
        have hBC := nativeLine_subset_component Delta F hAB.2.1 htB
        rw [←connectedComponentIn_eq htC] at hBC
        exact hBC
    exact connectedComponentIn_eq (hreach K hchain hy)

theorem native_moved_line_mem (Delta : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Delta)) {L : Set ℍ} (hL : L ∈ liftLines Delta F) (g : Delta) :
    (fun z : ℍ => g • z) '' L ∈ liftLines Delta F := by
  obtain ⟨c,hc,h,rfl⟩ := hL
  refine ⟨c,hc,g*h,?_⟩
  simp only [axisLift,image_image,mul_smul]

/-- Full core support is reduced to a literal, countable-index finite-chain
test over the actual group. No full-support Borel property is presumed. -/
theorem native_hull_eq_core_iff_all_lineChains (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (F : Finset (Classes.Primitive l.group))
    {L : Set ℍ} (hL : L ∈ liftLines l.group F) {x : ℍ} (hx : x ∈ L)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (upstairsCut l.group F) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : l.group, Relation.ReflTransGen
        (fun A B : Set ℍ => A ∈ liftLines l.group F ∧ B ∈ liftLines l.group F ∧ (A ∩ B).Nonempty)
        L ((fun z : ℍ => g • z) '' L) := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let := CoherentLift.lift_discrete (Deck Gamma) l
  have hxU := connectedComponentIn_subset (upstairsCut l.group F) x
    (nativeLine_subset_component l.group F hL hx hx)
  rw [native_hull_eq_core_iff_full_stabilizer Gamma l F x hxU hInt]
  constructor
  · intro hStab g
    apply (native_components_eq_iff_lineChain l.group F hL (native_moved_line_mem l.group F hL g)
      hx (show g • x ∈ (fun z : ℍ => g • z) '' L from ⟨x,hx,rfl⟩)).mp
    exact (hStab g).symm.trans (nativeComponent_image l.group F x hxU g)
  · intro hChain g
    have he := (native_components_eq_iff_lineChain l.group F hL (native_moved_line_mem l.group F hL g)
      hx (show g • x ∈ (fun z : ℍ => g • z) '' L from ⟨x,hx,rfl⟩)).mpr (hChain g)
    exact (nativeComponent_image l.group F x hxU g).trans he.symm

end WP.V5.Local.FullSupportStabilizer
