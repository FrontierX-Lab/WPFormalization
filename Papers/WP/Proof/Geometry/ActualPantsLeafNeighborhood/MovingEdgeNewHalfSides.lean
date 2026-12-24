import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualCarriedCuff
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.EndpointCuts WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k m : ℕ} (o : T.Orbit g n k) (p : T.Orbit g n m) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (τ : Fin m → H.Primitive g n X) (hτ : T.orbitMem p X τ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "D" => T.cut p
local notation "Q" => Cuts.cut p X τ hτ
local notation "C" e:max => (B).curves.trace (A.primitiveEquiv g n X (τ e))

private theorem cut_edge_two_distinct_ends {n m : ℕ} (M : MulticurveCutData n m)
    (e : Fin m) (v w : Fin M.components) (b c : Fin 2)
    (hb : M.edgeVertex (e,b) = v) (hc : M.edgeVertex (e,c) = w)
    (hne : v ≠ w) : ∀ s : Fin 2, M.edgeVertex (e,s) = v ∨ M.edgeVertex (e,s) = w := by
  intro s
  fin_cases b <;> fin_cases c <;> fin_cases s <;> first
    | exact Or.inl hb
    | exact Or.inr hc
    | exact (hne (hb.symm.trans hc)).elim

include RG hκ l in
/-- On the same actual refined cut, each new geodesic represented by a
loop in the waist-and-arc spine has a genuine half-side at the exterior
piece. Forgetting only the approached old waist labels puts the spine in
an open coarse piece. Restoring those labels adds only the retained leaves
and cannot move a new cuff onto such a leaf. -/
theorem moving_edge_new_half_sides_of_spine_loops
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ e, τ (ι e) = κ e)
    (R : (D).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ e, PantsLeafData (T.cut o) e (leaf e))
    (i j : Fin k) (v : Fin (D).components) (b₀ b₁ : Fin 2)
    (hI : (D).edgeVertex (ι i,b₀) = v) (hJ : (D).edgeVertex (ι j,b₁) = v)
    (hRoot : R.vertexMap v = pantsLeafRoot (T.cut o) leaf i)
    (S : Set (B).surface.Point) (hS : S ⊆ pruningPieceInterior (Q) v)
    (hLoops : ∀ e ∉ range ι, ∃ f : ClosedLoop (B).surface.Point,
      (primitiveLoop B (A.primitiveEquiv g n X (τ e))).UnorientedFreelyHomotopic f ∧
      f.trace ⊆ C (ι i) ∪ C (ι j) ∪ S) :
    ∀ e ∉ range ι, ∃ b : Fin 2, (D).edgeVertex (e,b) = v := by
  let L := {e : Fin m // e ≠ ι i ∧ e ≠ ι j}
  let Rn := Fintype.card L
  let J : Fin Rn ↪ Fin m :=
    (Fintype.equivFin L).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hRange (e : Fin m) : e ∈ range J ↔ e ≠ ι i ∧ e ≠ ι j := by
    constructor
    · rintro ⟨a,rfl⟩
      exact ((Fintype.equivFin L).symm a).property
    · intro h
      exact ⟨Fintype.equivFin L ⟨e,h⟩,congrArg Subtype.val ((Fintype.equivFin L).symm_apply_apply ⟨e,h⟩)⟩
  let q := RG.restrictOrbit J p
  have hq : T.orbitMem q X (τ ∘ J) := RG.orbitMem_restrict J p X τ hτ
  obtain ⟨R'⟩ := RG.cut_restrict J p
  let W := Cuts.cut q X (τ ∘ J) hq
  let ρ := actualRefinementParent AC Cuts J hτ hq
  have hCoarse := actualRefinementParent_subset AC Cuts J hτ hq v
  have hDeleted (e : Fin m) (hDel : e ∉ range J) : C e ⊆ pruningPieceInterior W (ρ v) := by
    intro x hx
    have hV : x ∈ frontier (pruningPieceInterior (Q) v) := by
      by_cases he : e = ι i
      · subst e
        exact (mem_pruningPiece_frontier (ho := hτ) AC Cuts).mpr ⟨ι i,b₀,hI,hx⟩
      · have he' : e = ι j := by
          by_contra hne
          exact hDel ((hRange e).mpr ⟨he,hne⟩)
        subst e
        exact (mem_pruningPiece_frontier (ho := hτ) AC Cuts).mpr ⟨ι j,b₁,hJ,hx⟩
    have hIn := closure_mono hCoarse (frontier_subset_closure hV)
    rw [closure_eq_self_union_frontier] at hIn
    apply hIn.resolve_right
    intro hFront
    obtain ⟨a,_,_,ha⟩ := (mem_pruningPiece_frontier (ho := hq) AC Cuts).mp hFront
    have hne : e ≠ J a := fun he => hDel ⟨a,he.symm⟩
    have hd := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X τ hτ).ne hne)).mp
      (T.orbit_disjoint p X τ hτ e (J a) hne)
    exact Set.disjoint_left.mp hd hx ha
  have hCarried : C (ι i) ∪ C (ι j) ∪ S ⊆ pruningPieceInterior W (ρ v) :=
    union_subset (union_subset (hDeleted (ι i) (fun h => ((hRange _).mp h).1 rfl))
      (hDeleted (ι j) (fun h => ((hRange _).mp h).2 rfl))) (hS.trans hCoarse)
  obtain ⟨wi,hWiFiber,hWi,_,_,_⟩ :=
    moving_edge_marked_leaf_preserved_in_actual_augmentation A T AC Cuts o p X κ hκ τ hτ
      hg ι hRead R leaf hleaf i
  obtain ⟨wj,hWjFiber,hWj,_,_,_⟩ :=
    moving_edge_marked_leaf_preserved_in_actual_augmentation A T AC Cuts o p X κ hκ τ hτ
      hg ι hRead R leaf hleaf j
  have hVi : v ≠ wi := by
    intro he
    exact pantsLeafRoot_ne_leaf_self (T.cut o) leaf hleaf i
      (hRoot.symm.trans ((hWiFiber v).mpr he))
  have hVj : v ≠ wj := by
    intro he
    exact pantsLeafRoot_ne_leaf (T.cut o) leaf hleaf i j
      (hRoot.symm.trans ((hWjFiber v).mpr he))
  have hAllowed (a : Fin (D).components) (h : R'.vertexMap a = R'.vertexMap v) :
      a = v ∨ a = wi ∨ a = wj := by
    have hReach := R'.fiber_connected v a h.symm
    induction hReach with
    | refl => exact Or.inl rfl
    | tail _ hStep _ =>
      obtain ⟨e,he,hc | hc⟩ := hStep
      all_goals
        first | rw [← hc.2]
        by_cases he' : e = ι i
        · subst e
          have hwi := (pantsLeaf_edge_iff (D) (ι i) wi hWi (ι i)).mpr rfl
          obtain hwi | hwi := hwi
          · exact (cut_edge_two_distinct_ends (D) (ι i) v wi b₀ 0 hI hwi hVi _).imp_right Or.inl
          · exact (cut_edge_two_distinct_ends (D) (ι i) v wi b₀ 1 hI hwi hVi _).imp_right Or.inl
        · have he'' : e = ι j := by
            by_contra hne
            exact he ((hRange e).mpr ⟨he',hne⟩)
          subst e
          have hwj := (pantsLeaf_edge_iff (D) (ι j) wj hWj (ι j)).mpr rfl
          obtain hwj | hwj := hwj
          · exact (cut_edge_two_distinct_ends (D) (ι j) v wj b₁ 0 hJ hwj hVj _).imp_right Or.inr
          · exact (cut_edge_two_distinct_ends (D) (ι j) v wj b₁ 1 hJ hwj hVj _).imp_right Or.inr
  intro e he
  have heJ := (hRange e).mpr ⟨fun h => he ⟨i,h.symm⟩,fun h => he ⟨j,h.symm⟩⟩
  obtain ⟨a,ha⟩ := heJ
  obtain ⟨f,hf,hfTrace⟩ := hLoops e he
  have hf' : (primitiveLoop B (A.primitiveEquiv g n X ((τ ∘ J) a))).UnorientedFreelyHomotopic f := by
    change (primitiveLoop B (A.primitiveEquiv g n X (τ (J a)))).UnorientedFreelyHomotopic f
    rwa [ha]
  obtain ⟨s,hs⟩ := moving_edge_actual_carried_loop_cuff_incidence
    A T AC Cuts q X (τ ∘ J) hq l a (ρ v) f hf' (hfTrace.trans hCarried)
  obtain ⟨b,hb⟩ := actualRefinementParent_retained_half_side AC Cuts J hτ hq a s
  change ρ ((D).edgeVertex (J a,b)) = (T.cut q).edgeVertex (a,s) at hb
  rw [ha,hs] at hb
  have hV := (actual_refinement_parent_eq_iff_gluing AC Cuts J hτ hq R'
    ((D).edgeVertex (e,b)) v).mp hb
  rcases hAllowed _ hV with h | h | h
  · exact ⟨b,h⟩
  · exfalso
    have hSide : (D).edgeVertex (e,0) = wi ∨ (D).edgeVertex (e,1) = wi := by
      fin_cases b
      · exact Or.inl h
      · exact Or.inr h
    exact he ⟨i,((pantsLeaf_edge_iff (D) (ι i) wi hWi e).mp hSide).symm⟩
  · exfalso
    have hSide : (D).edgeVertex (e,0) = wj ∨ (D).edgeVertex (e,1) = wj := by
      fin_cases b
      · exact Or.inl h
      · exact Or.inr h
    exact he ⟨j,((pantsLeaf_edge_iff (D) (ι j) wj hWj e).mp hSide).symm⟩

end WP.V5.Stage1.LeafNeighborhood
