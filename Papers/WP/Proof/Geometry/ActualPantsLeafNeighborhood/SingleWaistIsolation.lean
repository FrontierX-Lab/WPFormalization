import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PantsDictionary
import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.NestedCuts
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Distance
import Papers.WP.Proof.Geometry.ActualCoreInterior.Source

/-! The native core of one actual marked pants leaf is unchanged when
cutting the other waists of the same disjoint tuple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LeafNeighborhood
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.RandomGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

private theorem cutComponent_eq_of_retained_frontier
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {F E : Finset (Classes.Primitive Δ)} (hEF : E ⊆ F) (z : ℍ)
    (hz : z∈cutOpen Δ F) (hFront : frontier (cutComponent Δ F z) ⊆ upstairsCut Δ E) :
    cutComponent Δ F z = cutComponent Δ E z := by
  let C := cutComponent Δ F z
  let D := cutComponent Δ E z
  have hCZ : z∈C := mem_cutComponent Δ F z hz
  have hD : D ⊆ C ∪ (closure C)ᶜ := by
    intro x hx
    by_cases hxC : x∈closure C
    · left
      obtain h | h := (closure_eq_self_union_frontier C).subset hxC
      · exact h
      · exact False.elim ((cutComponent_subset Δ E z hx) (hFront h))
    · exact Or.inr hxC
  have hDis : Disjoint C (closure C)ᶜ := Set.disjoint_left.mpr (fun _ h hn => hn (subset_closure h))
  refine (WP.V5.CutFillingNonsimple.actual_component_mono Δ hEF z).antisymm ?_
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (cutComponent_open Δ F z) isClosed_closure.isOpen_compl hDis hD
    ⟨z,mem_cutComponent Δ E z (WP.V5.CutFillingNonsimple.cutOpen_antitone Δ hEF hz),hCZ⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

/-- The actual single-waist and multiple-waist cuts give the same upstairs
chamber, closed core, and intrinsic completion group for each physical
pants leaf. In particular the distinction between individual and joint
cutting does not change its original exterior funnel. -/
theorem native_pants_leaf_single_waist_cut
    (leaf : Fin k → Fin (T.cut o).components)
    (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i)) (i : Fin k)
    (z : ℍ)
    (hz : z∈cutOpen l.group (cutClasses (B).surface hc (B).curves l (physicalCut A X κ)))
    (hImage : sourceImage B hc l (cutClasses (B).surface hc (B).curves l (physicalCut A X κ)) z =
      ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) :
    let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
    let E := ({primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i))} :
      Finset (Classes.Primitive l.group))
    cutComponent l.group F z = cutComponent l.group E z ∧
      pieceDomain l.group F z = pieceDomain l.group E z ∧
      pieceGroup l.group F z = pieceGroup l.group E z := by
  let c₀ := A.primitiveEquiv g n X (κ i)
  let c := primitiveEquiv (B).surface hc (B).curves l c₀
  let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
  let E : Finset (Classes.Primitive l.group) := {c}
  have hc₀ : c₀∈physicalCut A X κ := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hEF : E ⊆ F := Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨c₀,hc₀,rfl⟩)
  have hProj := WP.V5.Stage1.CoreInterior.source_projection_continuous (B).surface hc l
  let C := cutComponent l.group F z
  let Y := ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model
  have hY : (B).surface.project '' C = Y := by
    exact (sourceImage_eq B hc l F z).symm.trans hImage
  have hFront : frontier C ⊆ upstairsCut l.group E := by
    intro x hx
    have hxno : x∉C := fun h => hx.2 ((cutComponent_open l.group F z).interior_eq.symm ▸ h)
    have hxFull : x∈upstairsCut l.group F := by
      by_contra hx'
      exact hxno ((pieceDomain_inter_cutOpen l.group F z hz).subset ⟨hx.1,hx'⟩)
    have hcl := mem_closure_image hProj.continuousAt hx.1
    rw [hY] at hcl
    have hno : (B).surface.project x∉Y := by
      intro hMem
      obtain ⟨y,hy,hyx⟩ := hY.symm.subset hMem
      have ho := cutComponent_subset l.group F z hy
      have hOpen := (physicalCutOpen_iff A T AC X κ l y).mp ho
      rw [hyx] at hOpen
      exact ((physicalCutOpen_iff A T AC X κ l x).mpr hOpen) hxFull
    have hp : (B).surface.project x∈frontier Y := ⟨hcl,fun h => hno (interior_subset h)⟩
    have hWaist : frontier Y = (B).curves.trace c₀ := by
      rw [←intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf i))]
      exact actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hLeaf i
    rw [hWaist] at hp
    exact ⟨c,Finset.mem_singleton_self c,(trace_mem_iff (B).surface hc (B).curves l c₀ x).mpr hp⟩
  have he := cutComponent_eq_of_retained_frontier l.group hEF z hz hFront
  refine ⟨he,congrArg closure he,?_⟩
  unfold pieceGroup pieceStabilizer
  rw [he]

/-- Embedding each original single-waist neighborhood and separating the
actual closed pants by `2R` gives the joint embedding of the simultaneous
cut. The equality of native completions is proved on the same surface. -/
theorem joint_original_pants_neighborhood_of_single_waist_and_separation
    (leaf : Fin k → Fin (T.cut o).components)
    (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (R : ℝ)
    (hz : ∀ i,z i∈cutOpen l.group (cutClasses (B).surface hc (B).curves l (physicalCut A X κ)))
    (hImage : ∀ i, sourceImage B hc l (cutClasses (B).surface hc (B).curves l (physicalCut A X κ)) (z i) =
      ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model)
    (hSingle : ∀ i,
      let E := ({primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i))} :
        Finset (Classes.Primitive l.group))
      InjOn (ambientMap l.group E (z i)) (coreNeighborhood l.group E (z i) R))
    (hSep : ∀ i j, i ≠ j → ∀ p∈range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∀ q∈range ((Cuts.cut o X κ hκ).piece (leaf j)).point, 2*R ≤ dist p q) :
    let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
    Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R)) := by
  let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
  let E (i : Fin k) : Finset (Classes.Primitive l.group) :=
    {primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ i))}
  change Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R))
  apply (joint_projection_injective_iff l.group _ z _).mpr
  constructor
  · intro i
    obtain ⟨hComp,hDomain,hGroup⟩ := native_pants_leaf_single_waist_cut A T AC Cuts o X κ hκ l
      leaf hLeaf i (z i) (hz i) (hImage i)
    have hz' : z i∈cutOpen l.group (E i) :=
      cutComponent_subset l.group (E i) (z i) (hComp ▸ mem_cutComponent l.group F (z i) (hz i))
    by_contra hFailure
    obtain ⟨δ,x,hδ,hx,hy⟩ := (not_injOn_iff_deck_collision l.group F (z i) (hz i) R).mp hFailure
    change pieceDomain l.group F (z i) = pieceDomain l.group (E i) (z i) at hDomain
    change pieceGroup l.group F (z i) = pieceGroup l.group (E i) (z i) at hGroup
    rw [hGroup] at hδ
    rw [hDomain] at hx hy
    exact ((not_injOn_iff_deck_collision l.group (E i) (z i) hz' R).mpr ⟨δ,x,hδ,hx,hy⟩) (hSingle i)
  · intro i j hij
    by_contra hFailure
    obtain ⟨δ,a,ha,b,hb,hd⟩ := intersecting_neighborhood_core_points l.group F (z i) (hz i)
      F (z j) (hz j) R R hFailure
    have hP (i : Fin k) (x : ℍ) (hx : x∈pieceDomain l.group F (z i)) :
        (B).surface.project x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point := by
      rw [intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf i)),← hImage i,sourceImage_eq]
      exact mem_closure_image (WP.V5.Stage1.CoreInterior.source_projection_continuous (B).surface hc l).continuousAt hx
    have hUpper : dist ((B).surface.project a) ((B).surface.project b) ≤ dist (δ • a) b := by
      rw [←sourceIsometry_projection (B).surface hc l a,←sourceIsometry_projection (B).surface hc l b,
        (sourceIsometry (B).surface hc l).isometry.dist_eq,←OrbitSurface.projection_smul l.group δ a]
      exact OrbitSurface.dist_projection_le l.group _ _
    have hLower := hSep i j hij _ (hP i a ha) _ (hP j b hb)
    linarith [hLower.trans hUpper]

end WP.V5.Stage1.LeafNeighborhood
