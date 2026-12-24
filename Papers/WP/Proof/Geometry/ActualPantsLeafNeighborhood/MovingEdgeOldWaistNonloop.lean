import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeSpineSideBarrier
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoincidentIncidences
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore

/-! A preserved marked pants leaf prevents its old waist from becoming a
loop in the native signed cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

universe u v w uT
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut IntrinsicBoundary MarkedCut GlobalFactory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance movingOldWaistNonloopDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance movingOldWaistNonloopFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" => primitiveEquiv (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X))
  hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X))
  hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀

include Cuts in
/-- A native marked waist with a physical pants leaf has different
root vertices on its two signed sides, in the actual cut catalogue. -/
theorem native_signed_vertices_distinct_of_actual_pants_leaf
    (i : Fin k) (c₀ : Fin (T.cut o).components) (hLeaf : PantsLeafData (T.cut o) i c₀)
    (c : Classes.Primitive l.group) (hF : c ∈ F)
    (hLabel : c = E (A.primitiveEquiv g n X (κ i))) :
    Function.Injective (fun b : Bool => ((globalSideEquiv l.group F HS HD).symm (⟨c,hF⟩,b)).1) := by
  let C := Cuts.cut o X κ hκ
  let e := globalSideEquiv l.group F HS HD
  have hPair : ((e.symm (⟨c,hF⟩,false)).1) ≠ ((e.symm (⟨c,hF⟩,true)).1) := by
    intro hSame
    obtain ⟨a,γ,hγ,hSignγ⟩ := exists_factory_signed_lift l.group F HS HD c hF false
    obtain ⟨b,δ,hδ,hSignδ⟩ := exists_factory_signed_lift l.group F HS HD c hF true
    have hGet (v : Components l.group F) (d : l.group)
        (hd : axisLift l.group c d ⊆ frontier (pieceDomain l.group F (lift l.group F v))) :
        (e.symm (⟨c,hF⟩,cutLiftSide l.group (lift l.group F v) c d)).1 = v := by
      let j : BoundaryCutLift l.group F (lift l.group F v) := ⟨(⟨c,hF⟩,d),hd⟩
      let s := boundaryCutLiftComponent l.group F (lift l.group F v) j
      have h := catalog_signature l.group F HS HD _ (lift_mem l.group F v) j
      have he : e ⟨v,s⟩ = (⟨c,hF⟩,cutLiftSide l.group (lift l.group F v) c d) :=
        (globalSideEquiv_forward l.group F HS HD v s).trans h
      rw [← he,e.symm_apply_apply]
    have hab : a = b := (hGet a γ hγ).symm.trans
      (by rw [hSignγ,hSame]; simpa only [hSignδ] using hGet b δ hδ)
    subst b
    let z := lift l.group F a
    have hz : z ∈ cutOpen l.group F := lift_mem l.group F a
    let Y := sourceImage B hc l F z
    have hNonempty : Y.Nonempty := by
      simp only [Y,sourceImage_eq]
      exact ⟨(B).surface.project z,z,mem_cutComponent l.group F z hz,rfl⟩
    have hPre : IsPreconnected Y := by
      change IsPreconnected (sourceIsometry (B).surface hc l '' ambientComponentImage l.group F z)
      exact (isPreconnected_connectedComponentIn.image _
        (OrbitSurface.continuous_projection l.group).continuousOn).image _
        (sourceIsometry (B).surface hc l).continuous.continuousOn
    have hCut : Y ⊆ cutComplement A κ := by
      simp only [Y,sourceImage_eq]
      rintro _ ⟨y,hy,rfl⟩
      exact (physicalCutOpen_iff A T AC X κ l y).mp (cutComponent_subset l.group F z hy)
    obtain ⟨q,hQ,_⟩ := WP.Critical.ShortConfiguration.cut_realization_unique_piece C Y hNonempty hPre hCut
    obtain ⟨y,hy,hY⟩ := exists_original_component_native_image A T AC o X κ hκ l C q
    have hZy : ambientComponentImage l.group F z = ambientComponentImage l.group F y := by
      apply ambient_images_eq_of_meet l.group F z y hz
      have hZ : (B).surface.project z ∈ Y := by
        simp only [Y,sourceImage_eq]
        exact ⟨z,mem_cutComponent l.group F z hz,rfl⟩
      refine ⟨OrbitSurface.projection l.group z,⟨z,mem_cutComponent l.group F z hz,rfl⟩,?_⟩
      have hYz := hQ hZ
      rw [← hY] at hYz
      obtain ⟨t,ht,he⟩ := hYz
      exact (sourceIsometry (B).surface hc l).injective (he.trans
        (sourceIsometry_projection (B).surface hc l z).symm) ▸ ht
    have hImage : Y = (C.piece q).point '' intrinsicInterior (C.piece q).model := by
      calc
        Y = sourceImage B hc l F y := by simp only [Y,sourceImage,hZy]
        _ = _ := hY
    let p₀ : BoundaryCutLift l.group F z := ⟨(⟨c,hF⟩,γ),hγ⟩
    let p₁ : BoundaryCutLift l.group F z := ⟨(⟨c,hF⟩,δ),hδ⟩
    have hOpp : cutLiftSide l.group z c γ ≠ cutLiftSide l.group z c δ := by
      simpa only [z,hSignγ,hSignδ] using Bool.false_ne_true
    have hBoth := moving_edge_coincident_cuff_both_actual_half_sides
      A T AC Cuts o X κ hκ l q z hz hImage i p₀ p₁ hLabel hLabel hOpp
    have hInc := (pantsLeaf_edge_iff (T.cut o) i c₀ hLeaf i).mpr rfl
    have hqc : q = c₀ := hInc.elim (fun h => (hBoth 0).symm.trans h) (fun h => (hBoth 1).symm.trans h)
    have hin : i ∈ (T.cut o).internalEdges {c₀} := by
      simpa only [MulticurveCutData.internalEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] using And.intro ((hBoth 0).trans hqc) ((hBoth 1).trans hqc)
    rw [hLeaf.no_internal] at hin
    exact Finset.notMem_empty i hin
  intro b b' he
  cases b <;> cases b'
  · rfl
  · exact (hPair he).elim
  · exact (hPair he.symm).elim
  · rfl

section Augmented

variable {m : ℕ} (p : T.Orbit g n m) (τ : Fin m → H.Primitive g n X)
  (hτ : T.orbitMem p X τ)

local notation "Ff" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X τ)

include Cuts hκ hτ in
/-- The original retained pants and exterior arc can lie on the closed
refined component. As soon as the interior of the arc is in this precise
actual root, their monodromy is already in the correct refined stabilizer. -/
theorem moving_edge_old_waist_spine_monodromy_le_refined_root
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : ℍ) (hzCut : z ∈ cutOpen l.group Ff) (K : Set (B).surface.Point)
    (hz : (B).surface.project z ∈ K)
    (hK : K ⊆ sourceImage B hc l Ff z ∪
      ⋃ i : Fin k, (B).curves.trace (A.primitiveEquiv g n X (κ i))) :
    CarrierMonodromy.carrierSubgroup (B).surface hc l K z hz ≤ pieceGroup l.group Ff z := by
  have hIF : F ⊆ Ff := by
    intro c hcF
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hcF
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,
      congrArg (A.primitiveEquiv g n X) (hRead i)⟩,rfl⟩
  refine original_spine_monodromy_le_actual_refined_piece (B).surface hc l Ff
    (PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l (physicalCut A X τ)
      (physicalCut_simple A T AC p X τ hτ))
    (PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l (physicalCut A X τ)
      (physicalCut_disjoint A T AC p X τ hτ)) F hIF
    ?_ z hzCut K hz ?_
  · intro c hcF
    obtain ⟨d,hd,he⟩ := Finset.mem_map.mp hcF
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨v,_,hLeaf,_,_⟩ := moving_edge_marked_leaf_preserved_in_actual_augmentation
      A T AC Cuts o p X κ hκ τ hτ hg ι hRead R leaf hleaf i
    exact native_signed_vertices_distinct_of_actual_pants_leaf
      A T AC Cuts p X τ hτ l (ι i) v hLeaf c (hIF hcF)
      (he.symm.trans (congrArg (fun a => E (A.primitiveEquiv g n X a)) (hRead i).symm))
  · rintro q ⟨x,hx,rfl⟩
    rcases hK hx with h | h
    · left
      obtain ⟨y,hy,rfl⟩ := h
      simpa only [IsometryEquiv.symm_apply_apply] using hy
    · right
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨y,rfl⟩ := (sourceIsometry (B).surface hc l).surjective x
      have hm : E (A.primitiveEquiv g n X (κ i)) ∈ F :=
        Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
      refine ⟨_,hm,?_⟩
      rw [← primitiveEquiv_trace (B).surface hc (B).curves l
        (A.primitiveEquiv g n X (κ i))] at hi
      obtain ⟨w,hw,he⟩ := hi
      simpa only [IsometryEquiv.symm_apply_apply] using
        ((sourceIsometry (B).surface hc l).injective he ▸ hw)

end Augmented

end WP.V5.Stage1.LeafNeighborhood
