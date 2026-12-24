import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicConnectedRealization
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativeGraph

/-! A positive-area geodesic partition of the actual finite-cut piece
selects an original common-boundary subfamily with no larger ratio. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut


/-- Every proper subfamily of an internal common-boundary cut leaves the
actual piece connected. The restored traces lie in both side closures,
and one restored trace is enough to connect the two sides. -/
theorem InternalCommonBoundaryWitness.isConnected_complement_of_proper_subfamily
    {B : BorderedGeometry.{0, 0}} {Q : IntrinsicPiece B}
    (W : InternalCommonBoundaryWitness Q) {r : ℕ}
    (ι : Fin r ↪ Fin W.size) (hProper : ¬ Function.Surjective ι) :
    IsConnected (WP.V5.EndpointCuts.internalPruningComplement Q (W.curve ∘ ι)) := by
  classical
  let O := WP.V5.EndpointCuts.internalPruningComplement Q W.curve
  let K := ConnectedComponents O
  have hTwo : Nat.card K = 2 := W.twoSides
  let e := (Nat.equivFinOfCardPos (show Nat.card K ≠ 0 by rw [hTwo]; decide)).trans (finCongr hTwo)
  let a := e.symm 0
  let b := e.symm 1
  let region := WP.V5.EndpointCuts.internalPruningSide Q W.curve
  have hC (c : K) : IsConnected (region c) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have he : WP.V5.EndpointCuts.internalPruningComponent Q W.curve (ConnectedComponents.mk x) =
        connectedComponent x := by
      ext p
      exact ConnectedComponents.coe_eq_coe'
    change IsConnected (Subtype.val '' WP.V5.EndpointCuts.internalPruningComponent Q W.curve
      (ConnectedComponents.mk x))
    rw [he]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hAll (c : K) : c = a ∨ c = b := by
    have hFin (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hFin (e c) with h | h
    · exact Or.inl (e.injective (h.trans (e.apply_symm_apply 0).symm))
    · exact Or.inr (e.injective (h.trans (e.apply_symm_apply 1).symm))
  have hO : O = region a ∪ region b := by
    ext x
    constructor
    · intro hx
      let p : O := ⟨x, hx⟩
      rcases hAll (ConnectedComponents.mk p) with h | h
      · exact Or.inl ⟨p, h, rfl⟩
      · exact Or.inr ⟨p, h, rfl⟩
    · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact p.property
  let trace (i : Fin W.size) := Q.model.curves.trace (W.curve i)
  let Z := ⋃ i : {j : Fin W.size // j ∉ range ι}, trace i.val
  obtain ⟨i, hi⟩ : ∃ i : Fin W.size, i ∉ range ι := not_forall.mp hProper
  obtain ⟨x, hx⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty Q.model (W.curve i)
  have hxZ : x ∈ Z := mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hZ (c : K) : Z ⊆ closure (region c) := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact frontier_subset_closure (W.common j.val c hj)
  have hExtended (c : K) : IsConnected (region c ∪ Z) :=
    (hC c).subset_closure subset_union_left (union_subset subset_closure (hZ c))
  have hJoined := IsConnected.union ⟨x, Or.inr hxZ, Or.inr hxZ⟩ (hExtended a) (hExtended b)
  have hRestore : WP.V5.EndpointCuts.internalPruningComplement Q (W.curve ∘ ι) = O ∪ Z := by
    ext y
    constructor
    · intro hy
      by_cases hyO : y ∈ O
      · exact Or.inl hyO
      · have hm : ∃ i, y ∈ trace i := by
          by_contra! h
          exact hyO h
        obtain ⟨j, hj⟩ := hm
        have hmiss : j ∉ range ι := by
          rintro ⟨k, rfl⟩
          exact hy k hj
        exact Or.inr (mem_iUnion.mpr ⟨⟨j, hmiss⟩, hj⟩)
    · intro hy k hk
      rcases hy with hyO | hyZ
      · exact hyO (ι k) hk
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hyZ
        have hne : j.val ≠ ι k := fun h => j.property ⟨k, h.symm⟩
        exact Set.disjoint_left.mp (W.disjoint j.val (ι k) hne) hj hk
  rw [hRestore, hO]
  convert hJoined using 1
  ext y
  simp only [mem_union]
  tauto

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "ν" => canonicalArea Γ C
local notation "Q" => IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd

/-- Step 5 selects a physical common boundary in the same actual piece.
Its two sides are connected, every retained curve is incident to both,
and the selected subfamily has no greater length-to-smaller-area ratio. -/
theorem actual_geodesic_partition_common_boundary_selection {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D)
    (hm : 0 < smallerSideArea Γ C D) :
    ∃ W : InternalCommonBoundaryWitness Q,
      range W.curve ⊆ (P.family : Set (Classes.Primitive Γ)) ∧
      0 < W.area.toReal ∧
      W.length / W.area.toReal ≤ P.length / smallerSideArea Γ C D ∧
      ∀ (r : ℕ) (ι : Fin r ↪ Fin W.size), ¬ Function.Surjective ι →
        IsConnected (WP.V5.EndpointCuts.internalPruningComplement Q (W.curve ∘ ι)) := by
  classical
  obtain ⟨G⟩ := finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz D P
  let mass (j : Fin G.graph.components) := (ν).real (geodesicComplementRegion Δ F z D (G.vertex j))
  let length (e : Fin G.edges) := Classes.length Γ (G.edge e).val
  have hLength (e : Fin G.edges) : 0 ≤ length e := (Classes.length_pos _ _).le
  have hHalf : smallerSideArea Γ C D ≤ (ν).real univ / 2 := by
    unfold smallerSideArea
    by_cases h : (ν).real D ≤ (ν).real univ / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith [lt_of_not_ge h])
  have hBlockHalf : vertexMass G.graph mass G.smallerBlock ≤ vertexMass G.graph mass Finset.univ / 2 := by
    rw [G.smallerMass, G.totalMass]
    exact hHalf
  have hBlock : G.smallerBlock.Nonempty := by
    by_contra h
    have hm' : 0 < vertexMass G.graph mass G.smallerBlock := by
      rw [G.smallerMass]
      exact hm
    rw [Finset.not_nonempty_iff_eq_empty.mp h, vertexMass, Finset.sum_empty] at hm'
    exact (lt_irrefl (0 : ℝ)) hm'
  obtain ⟨U, hU, hUc, hUHalf, hRatio⟩ := connected_cut_ratio_le
    G.graph G.connected mass length G.vertex_pos hLength G.smallerBlock hBlock hBlockHalf
  rw [G.totalMass] at hUHalf
  obtain ⟨R, S, hR, hRc, hCross, hArea⟩ := G.realizeCoarsening U hU hUc hUHalf
  obtain ⟨W, hFamily, hWLength, hWArea⟩ :=
    finiteGeodesicPartition_connected_commonBoundary_witness Δ hf F hs hd z hz S hR hRc
  have hMassPos : 0 < vertexMass G.graph mass U :=
    Finset.sum_pos (fun j _ => G.vertex_pos j) hU.1
  have hAreaW : W.area.toReal = vertexMass G.graph mass U := by
    rw [hWArea, hArea, ENNReal.toReal_ofReal hMassPos.le]
  have hLenW : W.length = boundaryLength G.graph length U := by
    have hF : S.family = (G.graph.crossingEdges U).image (fun e => (G.edge e).val) :=
      Finset.coe_injective (hCross.trans Finset.coe_image.symm)
    rw [hWLength]
    unfold FiniteGeodesicPartition.length boundaryLength
    rw [hF, Finset.sum_image]
    intro i _ j _ hij
    exact G.edge.injective (Subtype.ext hij)
  have hLenP : boundaryLength G.graph length G.smallerBlock ≤ P.length := by
    calc
      _ ≤ ∑ e, length e := by
        unfold boundaryLength
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hLength e)
      _ = P.length := by
        unfold FiniteGeodesicPartition.length
        change (∑ e, Classes.length Γ (G.edge e).val) = _
        rw [G.edge.sum_comp (fun c => Classes.length Γ c.val)]
        exact (Finset.sum_subtype P.family (fun _ => Iff.rfl) (Classes.length Γ)).symm
  refine ⟨W, ?_, hAreaW.symm ▸ hMassPos, ?_, ?_⟩
  · rw [hFamily, hCross]
    rintro c ⟨e, _, rfl⟩
    exact (G.edge e).property
  · rw [hLenW, hAreaW]
    apply hRatio.trans
    rw [G.smallerMass]
    exact div_le_div_of_nonneg_right hLenP hm.le
  · intro r ι hProper
    exact W.isConnected_complement_of_proper_subfamily ι hProper

/-- The actual internal infimum is bounded by the original partition's
ratio whenever that partition has positive smaller-side area. -/
theorem actual_geodesic_partition_internal_infimum_le_ratio {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) (hm : 0 < smallerSideArea Γ C D) :
    nativeInternalInfimum Δ hf F hs hd z hz ≤ ENNReal.ofReal
      (P.length / smallerSideArea Γ C D) := by
  obtain ⟨W, _, hArea, hRatio, _⟩ :=
    actual_geodesic_partition_common_boundary_selection Δ hf F hs hd z hz P hm
  have hFinite : W.area ≠ ∞ := by
    intro h
    simp [h] at hArea
  calc
    _ ≤ ENNReal.ofReal W.length / W.area := W.infimum_le_ratio
    _ = ENNReal.ofReal (W.length / W.area.toReal) := by
      rw [ENNReal.ofReal_div_of_pos hArea, ENNReal.ofReal_toReal hFinite]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hRatio

/-- An empty geodesic interface has zero smaller-side area in the same
actual finite-cut piece. -/
theorem actual_geodesic_partition_empty_interface_smaller_area_zero {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) (hEmpty : P.family = ∅) :
    smallerSideArea Γ C D = 0 := by
  let : PreconnectedSpace C :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn.closure
  let : PreconnectedSpace X := ⟨by
    rw [← (restrictedProjection_surjective Γ C).range_eq]
    exact isPreconnected_range (continuous_restrictedProjection Γ C)⟩
  have hFrontier : frontier D = ∅ := by
    rw [P.frontier_eq, hEmpty]
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]; rfl
  rcases frontier_eq_empty_iff.mp hFrontier with hD | hD
  · simp [hD, smallerSideArea]
  · simp [hD, smallerSideArea]

/-- The pointwise Step 5 inequality for every original finite geodesic
partition, including an empty interface. The actual dual graph and its
geometric coarsenings are obtained from the same partition. -/
theorem actual_geodesic_partition_threshold_mul_smaller_area_le_length {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D)
    {h : ℝ} (hH : ENNReal.ofReal h ≤ nativeInternalInfimum Δ hf F hs hd z hz) :
    h * smallerSideArea Γ C D ≤ P.length := by
  obtain ⟨G⟩ := finiteCut_nativeGeodesicGraph Δ F z hf hs hd hz D P
  by_cases hh : 0 ≤ h
  · exact threshold_mul_smallerSideArea_le_geodesic_length Δ hf F hs hd z hz P G hh hH
  have hm : 0 ≤ smallerSideArea Γ C D := by
    rw [← G.smallerMass]
    exact Finset.sum_nonneg fun j _ => (G.vertex_pos j).le
  have hLength : 0 ≤ P.length :=
    Finset.sum_nonneg fun c _ => (Classes.length_pos Γ c).le
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hh).le hm).trans hLength

end WP.Spectral.RelativeGeodesic
