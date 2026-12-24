import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeClosePantsArc
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgePreservedPants

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include hκ RG in
/-- The disjoint competitor is put in the last slot of one actual cut.
The original order and cusp sets are retained, and every pants leaf has
its actual native chamber. -/
theorem moving_edge_extend_cut_by_disjoint_competitor
    (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U) (hU : U.card = 2)
    (hne : ∀ i, β ≠ κ i)
    (hDis : ∀ i, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ i)))
      ((B).curves.trace (A.primitiveEquiv g n X β))) :
    let τ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
    let ι : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
    ∃ (p : T.Orbit g n (k+1)) (hp : T.orbitMem p X τ)
      (R : (T.cut p).Gluing ι (T.cut o))
      (pLeaf : Fin (k+1) → Fin (T.cut p).components),
      (∀ i, PantsLeafData (T.cut p) i (pLeaf i)) ∧
      (∀ i, (∀ b, R.vertexMap b = leaf i ↔ b = pLeaf (ι i)) ∧
        (T.cut p).cuspSet {pLeaf (ι i)} = (T.cut o).cuspSet {leaf i}) ∧
      (T.cut p).cuspSet {pLeaf (Fin.last k)} = U ∧
      let F := cutClasses (B).surface hc (B).curves l (physicalCut A X τ)
      ∃ z : Fin (k+1) → ℍ,
        (∀ i, z i ∈ cutOpen l.group F) ∧
        ∀ i, sourceImage B hc l F (z i) =
          ((Cuts.cut p X τ hp).piece (pLeaf i)).point ''
            intrinsicInterior ((Cuts.cut p X τ hp).piece (pLeaf i)).model := by
  let τ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
  let ι : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
  have hOld (i : Fin k) : τ i.castSucc = κ i := by simp only [τ,Fin.snoc_castSucc]
  have hNew : τ (Fin.last k) = β := by simp only [τ,Fin.snoc_last]
  have hInj : Function.Injective τ := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) j
      rw [hNew,hOld] at h
      exact False.elim (hne j h)
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
      · rw [hOld,hNew] at h
        exact False.elim (hne i h.symm)
      · rw [hOld,hOld] at h
        exact congrArg Fin.castSucc (T.orbit_injective o X κ hκ h)
  have hSimple : ∀ i, H.simple (τ i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hNew]
      exact H.planar_simple β U hβ
    · rw [hOld]
      exact T.orbit_simple o X κ hκ j
  have hDisjoint : ∀ i j, i ≠ j → T.disjoint (τ i) (τ j) := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun j _ => ?_) j
      rw [hNew,hOld]
      exact (AC.disjoint_iff g n X β (κ j) (hne j)).mpr (hDis j).symm
    · refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) j
      · rw [hOld,hNew]
        exact (AC.disjoint_iff g n X (κ i) β (hne i).symm).mpr (hDis i)
      · rw [hOld,hOld]
        exact T.orbit_disjoint o X κ hκ i j (fun he => h (congrArg Fin.castSucc he))
  obtain ⟨p,hp,_⟩ := T.orbit_partition X τ hInj hSimple hDisjoint
  have hRead : (fun i => τ (ι i)) = κ := funext hOld
  have hRestriction : T.orbitMem (RG.restrictOrbit ι p) X κ :=
    hRead ▸ RG.orbitMem_restrict ι p X τ hp
  have hOrbit : RG.restrictOrbit ι p = o :=
    (T.orbit_partition X κ (T.orbit_injective o X κ hκ) (T.orbit_simple o X κ hκ)
      (T.orbit_disjoint o X κ hκ)).unique hRestriction hκ
  obtain ⟨R⟩ : Nonempty ((T.cut p).Gluing ι (T.cut o)) := hOrbit ▸ RG.cut_restrict ι p
  have hRetain (i : Fin k) := moving_witness_pants_leaf_unchanged R (T.cut_stable p) i (leaf i) (hleaf i)
  choose old hFiber hOldLeaf hCusp using hRetain
  have hLast : H.planarSide (τ (Fin.last k)) = some U := hNew.symm ▸ hβ
  obtain ⟨v,hNewLeaf,hNewCusp⟩ := planar_two_cusp_leaf_labels (T.cut p) (T.cut_stable p)
    (Fin.last k) U ((T.planarSide_iff p X τ hp hg _ U).mp hLast) hU
  let pLeaf : Fin (k+1) → Fin (T.cut p).components := Fin.snoc old v
  have hPL (i : Fin (k+1)) : PantsLeafData (T.cut p) i (pLeaf i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [pLeaf,Fin.snoc_last] using hNewLeaf
    · simpa only [pLeaf,Fin.snoc_castSucc,ι,Function.Embedding.coeFn_mk] using hOldLeaf j
  refine ⟨p,hp,R,pLeaf,hPL,?_,?_,?_⟩
  · intro i
    change (∀ b, R.vertexMap b = leaf i ↔ b = pLeaf i.castSucc) ∧ _
    simpa only [pLeaf,ι,Function.Embedding.coeFn_mk,Fin.snoc_castSucc] using ⟨hFiber i,hCusp i⟩
  · simpa only [pLeaf,Fin.snoc_last] using hNewCusp
  · have source (i : Fin (k+1)) :=
      exists_original_component_native_image A T AC p X τ hp l (Cuts.cut p X τ hp) (pLeaf i)
    choose z hz hY using source
    exact ⟨z,hz,hY⟩

end WP.V5.Stage1.LeafNeighborhood
