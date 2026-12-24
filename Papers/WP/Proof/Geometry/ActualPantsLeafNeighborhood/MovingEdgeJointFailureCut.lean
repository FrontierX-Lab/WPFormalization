import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExteriorArc
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingAugmentedCut
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeMarkedExtension
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeStraightenedArcAvoidance
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeNewHalfSides

/-! A failed joint native radius produces the actual returning or connecting
spine and its short augmented cut, with all old marked curves retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.SourceLoops
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.ExteriorArc
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

/-- An actual exterior arc between designated old waists augments the
entire original cut. The returning and connecting cases retain their
original ordered labels and physical length bounds. -/
theorem moving_edge_actual_exterior_arc_augmented_cut_with_cells
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hPos : 0 < ℓ) (ha : Isometry a)
    (hTraceC : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hTraceD : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
        let J := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)
        let W := J \ F₀
        A.primitiveEquiv g n X (κ i) ∈ J ∧ A.primitiveEquiv g n X (κ j) ∈ J ∧
        W.card ≤ (if i=j then 2 else 1) ∧
        ((∑ f ∈ W,(B).curves.length f) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ) ∧
        (∀ f ∈ F₀ ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ F₀ ∪ W, ∀ h ∈ F₀ ∪ W, f≠h → Disjoint ((B).curves.trace f) ((B).curves.trace h)) := by
  let E := primitiveEquiv (B).surface hc (B).curves l
  let c (i : Fin k) := E (A.primitiveEquiv g n X (κ i))
  let I := sourceIsometry (B).surface hc l
  let π := OrbitSurface.projection l.group
  have hOld (i : Fin k) : A.primitiveEquiv g n X (κ i)∈F₀ :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hF (i : Fin k) : c i∈F := Finset.mem_map.mpr ⟨_,hOld i,rfl⟩
  have hE (i : Fin k) : (primitiveEquiv (B).surface hc (B).curves l).symm (c i) =
      A.primitiveEquiv g n X (κ i) := E.symm_apply_apply _
  have hMap : Finset.map (primitiveEquiv (B).surface hc (B).curves l).symm.toEmbedding F=F₀ := by
    change Finset.map E.symm.toEmbedding (Finset.map E.toEmbedding F₀) = F₀
    rw [Finset.map_map]
    have he : E.toEmbedding.trans E.symm.toEmbedding = Function.Embedding.refl _ := by
      ext f
      exact E.symm_apply_apply f
    rw [he,Finset.map_refl]
  let HS := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ hκ)
  let HD := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ hκ)
  have hStart' : π (a 0) ∈ Classes.trace l.group (c i) :=
    (trace_mem_iff (B).surface hc (B).curves l _ _).mpr hTraceC
  have hEnd' : π (a ℓ) ∈ Classes.trace l.group (c j) :=
    (trace_mem_iff (B).surface hc (B).curves l _ _).mpr hTraceD
  have hWaist (e : Fin k) : frontier (ambientComponentImage l.group F (z e)) =
      Classes.trace l.group (c e) := by
    apply Set.image_injective.mpr I.injective
    have hFront := I.toHomeomorph.image_frontier (ambientComponentImage l.group F (z e))
    change I '' frontier (ambientComponentImage l.group F (z e)) =
      frontier (sourceImage B hc l F (z e)) at hFront
    rw [hFront]
    change frontier (sourceImage B hc l F (z e)) =
      I '' Classes.trace l.group
        (primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ e)))
    rw [hY, ← intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf e)),
      actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf,
      primitiveEquiv_trace]
  have hFront (e : Fin k) (b : ℍ) (hb : π b ∈ Classes.trace l.group (c e)) :
      ∃ δ : l.group, axisLift l.group (c e) δ ⊆ frontier (pieceDomain l.group F (z e)) := by
    rw [← hWaist e, RegionCompletion.frontier_ambientComponentImage l.group F (z e) (hz e) HS HD] at hb
    obtain ⟨x,hx,hEq⟩ := hb
    have hTrace : π x ∈ Classes.trace l.group (c e) := by
      rw [← hWaist e, RegionCompletion.frontier_ambientComponentImage l.group F (z e) (hz e) HS HD]
      exact ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hp⟩ := hTrace
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff l.group v x).mp hp
    exact ⟨δ,cut_lift_whole_frontier l.group F HS HD (z e) (hz e) (c e) (hF e)
      δ x ⟨v,hv,hδ⟩ hx⟩
  obtain ⟨δ,hFδ⟩ := hFront i (a 0) hStart'
  obtain ⟨ε,hFε⟩ := hFront j (a ℓ) hEnd'
  have hInj' : InjOn (π ∘ a) (Icc 0 ℓ) := by
    intro p hp q hq he
    apply hInj hp hq
    exact congrArg I he
  have hCut (t : ℝ) (ht : t∈Ioo 0 ℓ) : a t∈cutOpen l.group F := by
    apply (physicalCutOpen_iff A T AC X κ l (a t)).mpr
    intro e he
    have he' : (B).surface.project (a t)∈frontier
        ((Q (leaf e)).point '' intrinsicInterior (Q (leaf e)).model) := by
      rw [←intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf e)),
        actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf e]
      exact he
    have ht' := frontier_subset_closure he'
    rw [←intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf e))] at ht'
    exact hAvoid t ht e ht'
  have hAcross (e : Fin k) (t : ℝ) (ht : t∈Ioo 0 ℓ) :
      π (a t) ∉ ambientComponentImage l.group F (z e) := by
    intro hb
    have h : (B).surface.project (a t) ∈ sourceImage B hc l F (z e) :=
      mem_image_of_mem I hb
    rw [hY e] at h
    exact hAvoid t ht e (image_subset_range _ _ h)
  refine ⟨hCut,?_⟩
  by_cases h : i=j
  · subst j
    obtain ⟨N,U,hN,hC,hV,hEdges,hI,hCard,hLen,hSimple,hDis⟩ :=
      moving_edge_returning_augmented_cut_with_cells B hc l F HS HD (z i) (hz i) (c i) (hF i) δ hFδ
        a ha ℓ hPos hInj' hStart' hEnd' hCut (hAcross i)
    refine ⟨N,U,?_,hC,hV,hEdges,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hE,union_self] using hN
    · simpa only [hE] using hI
    · simpa only [hE] using hI
    · simpa [hMap] using hCard
    · simpa [hMap,hE,A.length_eq] using hLen
    · simpa only [hMap] using hSimple
    · simpa only [hMap] using hDis
  · have hCD' : c i≠c j :=
      E.injective.ne ((A.primitiveEquiv g n X).injective.ne ((T.orbit_injective o X κ hκ).ne h))
    obtain ⟨N,U,hN,hC,hV,hEdges,hI,hJ,hCard,hLen,hSimple,hDis⟩ :=
      moving_edge_connecting_arc_augmented_cut_with_cells B hc l F HS HD (c i) (c j) (hF i) (hF j) hCD'
        (z i) (z j) (hz i) (hz j) δ ε hFδ hFε a ha ℓ hPos hInj' hStart' hEnd' hCut
        (fun t ht hq => hq.elim (hAcross i t ht) (hAcross j t ht))
    refine ⟨N,U,?_,hC,hV,hEdges,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hE] using hN
    · simpa only [hE] using hI
    · simpa only [hE] using hJ
    · simpa only [hMap,ite_eq_right h] using hCard
    · simpa only [hMap,hE,A.length_eq,ite_eq_right h] using hLen
    · simpa only [hMap] using hSimple
    · simpa only [hMap] using hDis

/-- The original ordered augmentation on the actual exterior arc. -/
theorem moving_edge_actual_exterior_arc_augmented_cut
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hPos : 0 < ℓ) (ha : Isometry a)
    (hTraceC : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hTraceD : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)
        let W := J \ F₀
        A.primitiveEquiv g n X (κ i) ∈ J ∧ A.primitiveEquiv g n X (κ j) ∈ J ∧
        W.card ≤ (if i=j then 2 else 1) ∧
        ((∑ f ∈ W,(B).curves.length f) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ) ∧
        (∀ f ∈ F₀ ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ F₀ ∪ W, ∀ h ∈ F₀ ∪ W, f≠h → Disjoint ((B).curves.trace f) ((B).curves.trace h)) := by
  obtain ⟨hCut,N,D,hN,_,_,_,hI,hJ,hCount,hLen,hSimple,hDis⟩ :=
    moving_edge_actual_exterior_arc_augmented_cut_with_cells A T AC Cuts o X κ hκ l leaf hleaf z hz hY
      i j a ℓ hPos ha hTraceC hTraceD hInj hAvoid
  exact ⟨hCut,N,D,hN,hI,hJ,hCount,hLen,hSimple,hDis⟩


/-- The old-waist endpoint incidences persist in one common piece of
the original ordered augmented cut. This is the actual piece containing
the entire original open exterior arc. -/
theorem moving_edge_actual_exterior_arc_root_witness_with_cells
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hℓ : 0 < ℓ) (ha : Isometry a)
    (h₀ : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (h₁ : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    ∃ (m : ℕ) (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X) (hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
        (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
      ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆
        ((Cuts.cut p X τ hτ).piece v).point '' intrinsicInterior ((Cuts.cut p X τ hτ).piece v).model ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
        essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l) ⊆ physicalCut A X τ := by
  obtain ⟨hOld,N,D,hN,hC,hV,hEdges,_,_,hCount,hLen,hSimple,hDis⟩ :=
    moving_edge_actual_exterior_arc_augmented_cut_with_cells A T AC Cuts o X κ hκ l leaf hleaf z hz hY
      i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  let J := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)
  let W := J \ F₀
  let S := F₀ ∪ W
  have hSubset : F₀ ⊆ S := Finset.subset_union_left
  have hDif : S \ F₀ = W := by
    ext e
    simp only [S,W,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hPreserve (f : (B).curves.Primitive) (hf : f ∈ W) :
      Disjoint (((B).surface.project ∘ a) '' Ioo 0 ℓ) ((B).curves.trace f) := by
    let c (e : Fin k) := A.primitiveEquiv g n X (κ e)
    have hf₀ := Finset.mem_sdiff.mp hf
    have hO (e : Fin k) : c e ∈ F₀ := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    have hcf (e : Fin k) : c e ≠ f := fun h => hf₀.2 (h ▸ hO e)
    have hD (e : Fin k) : Disjoint ((B).curves.trace (c e)) ((B).curves.trace f) :=
      hDis (c e) (Finset.mem_union_left W (hO e)) f (Finset.mem_union_right F₀ hf) (hcf e)
    exact moving_edge_actual_straightened_frontier_avoids_arc B hc l N D (c i) (c j) f
      a ha ℓ hℓ h₀ h₁ hN (hD i) (hD j) hf₀.1
  have hOrdered := moving_edge_actual_augmented_cut_ordered_new_slots A T AC RG o X κ hκ
    S hSubset hSimple hDis
  dsimp only at hOrdered
  rw [hDif] at hOrdered
  obtain ⟨p,ι,τ,hτ,hread,⟨U⟩,hSum,hSlots⟩ := hOrdered
  have hFine : ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆ cutComplement A τ := by
    rintro _ ⟨t,ht,rfl⟩ e he
    by_cases h : e ∈ range ι
    · obtain ⟨b,rfl⟩ := h
      rw [hread] at he
      exact (physicalCutOpen_iff A T AC X κ l (a t)).mp (hOld t ht) b he
    · have hf := (hSlots (A.primitiveEquiv g n X (τ e))).mpr ⟨e,h,rfl⟩
      exact Set.disjoint_left.mp (hPreserve _ hf) ⟨t,ht,rfl⟩ he
  have hOut : ¬ ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model := by
    intro h
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hℓ
    exact hAvoid t ht i (image_subset_range _ _ (h ⟨t,ht,rfl⟩))
  let E := sourceIsometry (B).surface hc l
  have hCont : Continuous ((B).surface.project ∘ a) := by
    have hProj : (B).surface.project ∘ a = E ∘ (OrbitSurface.projection l.group ∘ a) := by
      ext t
      exact (sourceIsometry_projection (B).surface hc l (a t)).symm
    rw [hProj]
    exact E.continuous.comp ((OrbitSurface.continuous_projection l.group).comp ha.continuous)
  obtain ⟨v,b₀,b₁,hArc,hb₀,hb₁,hNe,hRoot⟩ :=
    moving_edge_actual_augmented_connecting_incidence A T AC Cuts o p X κ hκ τ hτ
      hg ι hread U leaf hleaf _ hCont ℓ hℓ hFine i j h₀ h₁ hOut
  let Arc := ((B).surface.project ∘ a) '' Ioo 0 ℓ
  have hSpine : N.support ⊆
      (B).curves.trace (A.primitiveEquiv g n X (τ (ι i))) ∪
      (B).curves.trace (A.primitiveEquiv g n X (τ (ι j))) ∪ Arc := by
    rw [hN,hread i,hread j]
    rintro _ (h | ⟨t,ht,rfl⟩)
    · exact Or.inl h
    · by_cases ht₀ : t = 0
      · subst t
        exact Or.inl (Or.inl h₀)
      by_cases ht₁ : t = ℓ
      · subst t
        exact Or.inl (Or.inr h₁)
      exact Or.inr ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩,rfl⟩
  have hLoops (e : Fin (k+W.card)) (he : e ∉ range ι) :
      ∃ f : ClosedLoop (B).surface.Point,
        (primitiveLoop B (A.primitiveEquiv g n X (τ e))).UnorientedFreelyHomotopic f ∧
        f.trace ⊆ (B).curves.trace (A.primitiveEquiv g n X (τ (ι i))) ∪
          (B).curves.trace (A.primitiveEquiv g n X (τ (ι j))) ∪ Arc := by
    have hJ := (Finset.mem_sdiff.mp ((hSlots _).mpr ⟨e,he,rfl⟩)).1
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hJ
    have hClass : (primitiveLoop B (A.primitiveEquiv g n X (τ e))).UnorientedFreelyHomotopic
        (essentialFrontier B N D CY q) := by
      simpa only [hq] using straightenedLoop_class B hc (sourceLoopStraightening B hc l)
        (essentialFrontier B N D CY) (essentialFrontier_simple B N D CY)
        (essentialFrontier_positive B N D CY) q
    let f := ClosedLoop.postcompose (cycleClosedLoop N D.rotation CY q.val) (boundaryWalk N D.rotation)
    refine ⟨f, ClosedLoop.unoriented_trans hClass
      (Or.inl (frontierCycle_homotopic_walk B N D CY q.val)), ?_⟩
    rintro _ ⟨s,rfl⟩
    exact hSpine (boundaryWalk_mem_support N D.rotation _)
  have hNew := moving_edge_new_half_sides_of_spine_loops A T AC Cuts RG o p X κ hκ τ hτ l
    hg ι hread U leaf hleaf i j v b₀ b₁ hb₀ hb₁ hRoot Arc hArc hLoops
  have hJ : J ⊆ physicalCut A X τ := by
    intro d hd
    by_cases h : d ∈ F₀
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨ι e,Finset.mem_univ _,
        congrArg (A.primitiveEquiv g n X) (hread e)⟩
    · obtain ⟨e,_,he⟩ := (hSlots d).mp (Finset.mem_sdiff.mpr ⟨hd,h⟩)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,he⟩
  exact ⟨W.card,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hread,hSum.trans_le hLen,hArc,hb₀,hb₁,hNe,hRoot,hNew,
    N,D,hN,hC,hV,hEdges,hJ⟩

/-- The original exterior arc witness with all marked and new half-sides. -/
theorem moving_edge_actual_exterior_arc_root_witness_with_new_half_sides
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hℓ : 0 < ℓ) (ha : Isometry a)
    (h₀ : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (h₁ : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    ∃ (m : ℕ) (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X) (hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
        (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
      ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆
        ((Cuts.cut p X τ hτ).piece v).point '' intrinsicInterior ((Cuts.cut p X τ hτ).piece v).model ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) := by
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,hArc,hb₀,hb₁,hNe,hRoot,hNew,_⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_cells A T AC Cuts o X κ hκ l RG hg
      leaf hleaf z hz hY i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  exact ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,hArc,hb₀,hb₁,hNe,hRoot,hNew⟩


/-- The old-waist endpoint incidences persist in one common piece of
the original ordered augmented cut. This is the actual piece containing
the entire original open exterior arc. -/
theorem moving_edge_actual_exterior_arc_root_witness
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hℓ : 0 < ℓ) (ha : Isometry a)
    (h₀ : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (h₁ : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    ∃ (m : ℕ) (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X) (hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
        (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
      ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆
        ((Cuts.cut p X τ hτ).piece v).point '' intrinsicInterior ((Cuts.cut p X τ hτ).piece v).model ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i := by
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hm,hread,hLen,hArc,hb₀,hb₁,hNe,hRoot,_⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_new_half_sides A T AC Cuts o X κ hκ l
      RG hg leaf hleaf z hz hY i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  exact ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hm,hread,hLen,hArc,hb₀,hb₁,hNe,hRoot⟩

/-- A first native collision gives the actual augmented root piece with
both marked incidences of the short arc. The old half-side labels live
on the same original ordered WP orbit as the length budget. -/
theorem moving_edge_joint_failure_actual_root_witness_with_new_half_sides
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _=>R))) :
    ∃ (i j : Fin k) (ℓ : ℝ) (m : ℕ), 0 < ℓ ∧ ℓ < 2*R ∧ m ≤ (if i=j then 2 else 1) ∧
      ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
        (τ : Fin (k+m) → H.Primitive g n X) (U : (T.cut p).Gluing ι (T.cut o))
        (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
        T.orbitMem p X τ ∧ (∀ e, τ (ι e) = κ e) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
        (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
        (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
        (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) := by
  obtain ⟨_,_,_,i,j,_,_,a,ℓ,_,_,_,hPos,hShort,ha,_,_,hTraceC,hTraceD,hInj,_,hAvoid,_⟩ :=
    moving_edge_first_exterior_arc_of_failure A T AC Cuts o X κ hκ l leaf hleaf z hz hY R hFail
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hm,hRead,hLen,_,hSide₀,hSide₁,hNe,hRoot,hNew⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_new_half_sides A T AC Cuts o X κ hκ l RG hg leaf hleaf z hz hY
      i j a ℓ hPos ha hTraceC hTraceD hInj hAvoid
  exact ⟨i,j,ℓ,m,hPos,hShort,hm,p,ι,τ,U,v,b₀,b₁,hτ,hRead,hLen,hSide₀,hSide₁,hNe,hRoot,hNew⟩

/-- A first native collision gives the actual augmented root piece with
both marked incidences of the short arc. The old half-side labels live
on the same original ordered WP orbit as the length budget. -/
theorem moving_edge_joint_failure_actual_root_witness
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _=>R))) :
    ∃ (i j : Fin k) (ℓ : ℝ) (m : ℕ), 0 < ℓ ∧ ℓ < 2*R ∧ m ≤ (if i=j then 2 else 1) ∧
      ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
        (τ : Fin (k+m) → H.Primitive g n X) (U : (T.cut p).Gluing ι (T.cut o))
        (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
        T.orbitMem p X τ ∧ (∀ e, τ (ι e) = κ e) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
        (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
        (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i := by
  obtain ⟨i,j,ℓ,m,hPos,hShort,hm,p,ι,τ,U,v,b₀,b₁,hτ,hRead,hLen,hSide₀,hSide₁,hNe,hRoot,_⟩ :=
    moving_edge_joint_failure_actual_root_witness_with_new_half_sides A T AC Cuts o X κ hκ l
      RG hg leaf hleaf z hz hY R hFail
  exact ⟨i,j,ℓ,m,hPos,hShort,hm,p,ι,τ,U,v,b₀,b₁,hτ,hRead,hLen,hSide₀,hSide₁,hNe,hRoot⟩

/-- A failed first native joint radius gives an actual short witness
network. Its essential frontier contributes at most two new curves in
the returning case or one in the connecting case. The augmentation
is a single simple disjoint cut on the original surface. -/
theorem moving_edge_joint_failure_actual_short_cut
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _=>R))) :
    ∃ (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < 2*R ∧ Isometry a ∧
      InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
      (∀ t∈Ioo 0 ℓ, a t∈cutOpen l.group F) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)
        let W := J \ F₀
        A.primitiveEquiv g n X (κ i) ∈ J ∧ A.primitiveEquiv g n X (κ j) ∈ J ∧
        W.card ≤ (if i=j then 2 else 1) ∧
        ((∑ f ∈ W,(B).curves.length f) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ) ∧
        (∀ f ∈ F₀ ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ F₀ ∪ W, ∀ h ∈ F₀ ∪ W, f≠h → Disjoint ((B).curves.trace f) ((B).curves.trace h)) := by
  obtain ⟨_,_,_,i,j,_,_,a,ℓ,_,_,_,hPos,hShort,ha,_,_,hTraceC,hTraceD,hInj,_,hAvoid,_⟩ :=
    moving_edge_first_exterior_arc_of_failure A T AC Cuts o X κ hκ l leaf hleaf z hz hY R hFail
  obtain ⟨hCut,hWitness⟩ :=
    moving_edge_actual_exterior_arc_augmented_cut A T AC Cuts o X κ hκ l leaf hleaf z hz hY
      i j a ℓ hPos ha hTraceC hTraceD hInj hAvoid
  exact ⟨i,j,a,ℓ,hPos,hShort,ha,hInj,hCut,hWitness⟩

/-- The genuine augmented orbit obtained from a native joint collision
retains the original marked tuple in order. Its new-slot length sum is
exactly the sum of the new essential physical cuff lengths. -/
theorem moving_edge_joint_failure_marked_witness
    (RG : MulticurveRestrictionGeometry G H T)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ) (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _=>R))) :
    ∃ (i j : Fin k) (ℓ : ℝ) (m : ℕ),
      0<ℓ ∧ ℓ<2*R ∧ m≤(if i=j then 2 else 1) ∧
      ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m)) (τ : Fin (k+m) → H.Primitive g n X),
        T.orbitMem p X τ ∧ (∀ i,τ (ι i)=κ i) ∧ Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ := by
  obtain ⟨i,j,a,ℓ,hPos,hShort,_,_,_,N,D,_,_,_,hCard,hLen,hS,hD⟩ :=
    moving_edge_joint_failure_actual_short_cut A T AC Cuts o X κ hκ l leaf hleaf z hz hY R hFail
  let J := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)
  let V := J \ F₀
  let S := F₀ ∪ V
  have hSubset : F₀ ⊆ S := Finset.subset_union_left
  have hDif : S \ F₀=V := by
    ext e
    simp only [S,V,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hWitness :=
    moving_edge_actual_augmented_cut_ordered_new_lengths A T AC RG o X κ hκ S hSubset hS hD
  dsimp only at hWitness
  rw [hDif] at hWitness
  obtain ⟨p,ι,τ,hp,hread,hglue,hSum⟩ := hWitness
  exact ⟨i,j,ℓ,V.card,hPos,hShort,hCard,p,ι,τ,hp,hread,hglue,hSum.trans_le hLen⟩

end WP.V5.Stage1.LeafNeighborhood
