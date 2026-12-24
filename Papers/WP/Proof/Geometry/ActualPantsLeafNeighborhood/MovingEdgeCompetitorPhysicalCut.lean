import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCompetitorCrossing
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeJointFailureCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.RandomGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.SourceLoops WP.V5.Stage1.LeafGenerators WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

/-- The crossing-competitor branch of K.11 produces an actual augmented cut
for the original ordered WP tuple, with the original waist and arc budgets. -/
theorem moving_edge_competitor_physical_short_cut_with_exterior_arc
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i : Fin k) (β : H.Primitive g n X) (hne : β ≠ κ i) (hSimple : H.simple β)
    (hCross : ((B).curves.trace (A.primitiveEquiv g n X β) ∩
      (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < H.length β ∧ Isometry a ∧
      InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
      (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∧
      (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      (∀ t ∈ Ioo 0 ℓ, ∀ j, (B).surface.project (a t) ∉ range (Q (leaf j)).point) ∧
      (∀ L ∈ liftLines l.group F, a 0 ∈ L → a ℓ ∉ L) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc
          (sourceLoopStraightening B hc l)
        let W := J \ F₀
        A.primitiveEquiv g n X (κ i) ∈ J ∧ A.primitiveEquiv g n X (κ j) ∈ J ∧
        W.card ≤ (if i = j then 2 else 1) ∧
        (∑ f ∈ W, (B).curves.length f) ≤
          (if i = j then H.length (κ i) else H.length (κ i) + H.length (κ j)) + 2 * ℓ ∧
        (∀ f ∈ F₀ ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ F₀ ∪ W, ∀ j ∈ F₀ ∪ W, f ≠ j → Disjoint ((B).curves.trace f) ((B).curves.trace j)) := by
  let e := primitiveEquiv (B).surface hc (B).curves l
  let E := sourceIsometry (B).surface hc l
  let v (j : Fin k) : F :=
    ⟨e (A.primitiveEquiv g n X (κ j)), Finset.mem_map.mpr
      ⟨_, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩, rfl⟩⟩
  have hBij : Function.Bijective v := by
    constructor
    · intro j j' hj
      exact (T.orbit_injective o X κ hκ)
        ((A.primitiveEquiv g n X).injective (e.injective (congrArg Subtype.val hj)))
    · rintro ⟨c,hcF⟩
      obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hcF
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨j,rfl⟩
  let labels := Equiv.ofBijective v hBij
  let w₀ (c : F) : ℍ := z (labels.symm c)
  have hw (j : Fin k) : w₀ (labels j) = z j := by simp [w₀]
  have hwCut (c : F) : w₀ c ∈ cutOpen l.group F := hz _
  let b := e (A.primitiveEquiv g n X β)
  have HS := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ hκ)
  have HD := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ hκ)
  have hWaist (c : F) : frontier (ambientComponentImage l.group F (w₀ c)) = Classes.trace l.group c.val := by
    obtain ⟨j,rfl⟩ := labels.surjective c
    rw [hw j]
    apply Set.image_injective.mpr E.injective
    have hFront := E.toHomeomorph.image_frontier (ambientComponentImage l.group F (z j))
    change E '' frontier (ambientComponentImage l.group F (z j)) =
      frontier (sourceImage B hc l F (z j)) at hFront
    rw [hFront]
    change frontier (sourceImage B hc l F (z j)) =
      E '' Classes.trace l.group (e (A.primitiveEquiv g n X (κ j)))
    rw [hY, ← intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf j)),
      actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf,
      primitiveEquiv_trace]
  have hCore : InjOn (ambientMap l.group F (w₀ (labels i))) (CutNeighborhood.coreImage l.group F (w₀ (labels i))) := by
    rw [hw]
    obtain ⟨completion⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l
      (leaf i) (z i) (hz i) (hY i)
    exact ambient_core_injective_of_completion A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i)
      completion (actual_pants_leaf_point_injective A T AC Cuts o X κ hκ i (leaf i) (hleaf i))
  have hNativeCross : (Classes.trace l.group b ∩ Classes.trace l.group (labels i).val).Nonempty := by
    have h := PrimitiveTransport.primitiveEquiv_trace_inter (B).surface hc (B).curves l
      (A.primitiveEquiv g n X β) (A.primitiveEquiv g n X (κ i))
    change E '' (Classes.trace l.group b ∩ Classes.trace l.group (labels i).val) = _ at h
    rw [← h, Set.image_nonempty] at hCross
    exact hCross
  have hNativeDistinct : b ≠ (labels i).val :=
    e.injective.ne ((A.primitiveEquiv g n X).injective.ne hne)
  obtain ⟨hVisit,hOutside⟩ := moving_edge_competitor_trace_crossing_visits l.group F HS HD
    (w₀ (labels i)) (hwCut (labels i)) hCore (labels i).val (labels i).property
    (hWaist (labels i)) b hNativeDistinct hNativeCross
  have hSimpleB : SimpleTrace B (A.primitiveEquiv g n X β) := (AC.simple_iff g n X β).mp hSimple
  have hSimpleNative := (PrimitiveTransport.primitiveEquiv_simple_iff (B).surface hc (B).curves l
    (A.primitiveEquiv g n X β)).mp hSimpleB
  obtain ⟨d,a,ℓ,hℓ,hLen,ha,haInj,h₀,h₁,haCut,hAvoid,N,D,hN,hiJ,hdJ,hCard,hBudget,hAllSimple,hAllDis⟩ :=
    moving_edge_competitor_augmented_cut_with_exterior_arc B hc l F HS HD w₀ hwCut hWaist (labels i) b
      hSimpleNative hVisit hOutside
  let j := labels.symm d
  have hj : labels j = d := labels.apply_symm_apply d
  have eLabel (p : Fin k) : (primitiveEquiv (B).surface hc (B).curves l).symm (labels p).val =
      A.primitiveEquiv g n X (κ p) := e.symm_apply_apply _
  have hMarkedMap : (F).map (primitiveEquiv (B).surface hc (B).curves l).symm.toEmbedding = F₀ := by
    change Finset.map e.symm.toEmbedding (Finset.map e.toEmbedding F₀) = F₀
    rw [Finset.map_map]
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ := by
      ext f
      exact e.symm_apply_apply f
    rw [he,Finset.map_refl]
  have hLenB : Classes.length l.group b = H.length β :=
    (primitiveEquiv_length (B).surface hc (B).curves l (A.primitiveEquiv g n X β)).trans
      (A.length_eq g n X β)
  have hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) := by
    intro r hr s hs he
    apply haInj hr hs
    apply E.injective
    simpa only [Function.comp_apply, E, CoherentLift.sourceIsometry_projection] using he
  have hEq : (labels i = labels j) = (i = j) := propext labels.injective.eq_iff
  rw [← hj] at h₁ hN hdJ hCard hBudget
  have hTrace (p : Fin k) (x : ℍ)
      (hx : OrbitSurface.projection l.group x ∈ Classes.trace l.group (labels p).val) :
      (B).surface.project x ∈ (B).curves.trace (A.primitiveEquiv g n X (κ p)) :=
    (trace_mem_iff (B).surface hc (B).curves l _ _).mp hx

  have hOld (t : ℝ) (ht : t ∈ Ioo 0 ℓ) (d : Fin k) :
      (B).surface.project (a t) ∉ range (Q (leaf d)).point := by
    intro h
    have he : range (Q (leaf d)).point = E '' closure (ambientComponentImage l.group F (w₀ (labels d))) := by
      rw [intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf d)),
        ← hY d,hw d]
      exact (E.toHomeomorph.image_closure _).symm
    rw [he,← sourceIsometry_projection (B).surface hc l (a t)] at h
    obtain ⟨q,hq,hqEq⟩ := h
    exact hAvoid t ht (labels d) (E.injective hqEq ▸ hq)
  refine ⟨j,a,ℓ,hℓ,hLen.trans_eq hLenB,ha,hInj,hTrace i _ h₀,hTrace j _ h₁,haCut,hOld,
    competitor_excursion_distinct_cut_walls l.group F a ha ℓ hℓ haCut,N,D,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [eLabel] using hN
  · simpa only [eLabel] using hiJ
  · simpa only [eLabel] using hdJ
  · simpa only [hMarkedMap,hEq] using hCard
  · simpa only [hMarkedMap,hEq,eLabel,A.length_eq] using hBudget
  · simpa only [hMarkedMap] using hAllSimple
  · simpa only [hMarkedMap] using hAllDis

/-- The original length and component data for a crossing competitor. -/
theorem moving_edge_competitor_physical_short_cut
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i : Fin k) (β : H.Primitive g n X) (hne : β ≠ κ i) (hSimple : H.simple β)
    (hCross : ((B).curves.trace (A.primitiveEquiv g n X β) ∩
      (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < H.length β ∧ Isometry a ∧
      InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
      (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∧
      (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      (∀ L ∈ liftLines l.group F, a 0 ∈ L → a ℓ ∉ L) ∧
      ∃ (N : EmbeddedNetwork.{u,0} (B).surface.Point) (D : NeighborhoodData N),
        N.support = (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∪
          (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∪ ((B).surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc
          (sourceLoopStraightening B hc l)
        let W := J \ F₀
        A.primitiveEquiv g n X (κ i) ∈ J ∧ A.primitiveEquiv g n X (κ j) ∈ J ∧
        W.card ≤ (if i = j then 2 else 1) ∧
        (∑ f ∈ W, (B).curves.length f) ≤
          (if i = j then H.length (κ i) else H.length (κ i) + H.length (κ j)) + 2 * ℓ ∧
        (∀ f ∈ F₀ ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ F₀ ∪ W, ∀ j ∈ F₀ ∪ W, f ≠ j → Disjoint ((B).curves.trace f) ((B).curves.trace j)) := by
  obtain ⟨j,a,ℓ,hℓ,hL,ha,hInj,h₀,h₁,hCut,_,hWalls,hAugment⟩ :=
    moving_edge_competitor_physical_short_cut_with_exterior_arc A T AC Cuts o X κ hκ l
      leaf hleaf z hz hY i β hne hSimple hCross
  exact ⟨j,a,ℓ,hℓ,hL,ha,hInj,h₀,h₁,hCut,hWalls,hAugment⟩

/-- A crossing competing waist contributes an actual augmented orbit and
recovers all of the old cuts in their original order. This is the direct
geometric witness for the marked counting integral in (K.11). -/
theorem moving_edge_competitor_marked_witness
    (RG : MulticurveRestrictionGeometry G H T)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i : Fin k) (β : H.Primitive g n X) (hne : β ≠ κ i) (hSimple : H.simple β)
    (hCross : ((B).curves.trace (A.primitiveEquiv g n X β) ∩
      (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (j : Fin k) (ℓ : ℝ) (m : ℕ),
      0 < ℓ ∧ ℓ < H.length β ∧ m ≤ (if i = j then 2 else 1) ∧
      ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m)) (τ : Fin (k+m) → H.Primitive g n X),
        T.orbitMem p X τ ∧ (∀ d, τ (ι d) = κ d) ∧ Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤
          (if i = j then H.length (κ i) else H.length (κ i) + H.length (κ j)) + 2 * ℓ := by
  obtain ⟨j,_,ℓ,hPos,hShort,_,_,_,_,_,_,N,D,_,_,_,hCard,hLen,hS,hD⟩ :=
    moving_edge_competitor_physical_short_cut A T AC Cuts o X κ hκ l leaf hleaf z hz hY
      i β hne hSimple hCross
  let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc
    (sourceLoopStraightening B hc l)
  let W := J \ F₀
  let S := F₀ ∪ W
  have hDif : S \ F₀ = W := by
    ext e
    simp only [S,W,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have hWitness := moving_edge_actual_augmented_cut_ordered_new_lengths A T AC RG o X κ hκ
    S Finset.subset_union_left hS hD
  dsimp only at hWitness
  rw [hDif] at hWitness
  obtain ⟨p,ι,τ,hp,hread,hglue,hSum⟩ := hWitness
  exact ⟨j,ℓ,W.card,hPos,hShort,hCard,p,ι,τ,hp,hread,hglue,hSum.trans_le hLen⟩

end WP.V5.Stage1.LeafNeighborhood
