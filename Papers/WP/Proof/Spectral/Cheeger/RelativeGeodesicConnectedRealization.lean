import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativePartition
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! An internal geodesic partition with two connected sides is a candidate for
the original common-boundary infimum, with the same length and smaller area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.EndpointCuts

private theorem componentIn_eq_of_open_union {A : Type*} [TopologicalSpace A]
    {S U V : Set A} (hS : S = U ∪ V) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hconn : IsConnected U) {p : A} (hp : p ∈ U) :
    connectedComponentIn S p = U := by
  have hsub : U ⊆ S := hS ▸ subset_union_left
  have hpS : p ∈ S := hsub hp
  have hsubUnion : connectedComponentIn S p ⊆ U ∪ V := by
    rw [← hS]
    exact connectedComponentIn_subset S p
  have hcover := (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn)
    U V hU hV hsubUnion (by simp [disjoint_iff_inter_eq_empty.mp hUV])
  exact Subset.antisymm (hcover.resolve_right fun h => Set.disjoint_left.mp hUV hp
    (h (mem_connectedComponentIn hpS))) (hconn.isPreconnected.subset_connectedComponentIn hp hsub)

private theorem componentImage_eq_componentIn {A : Type*} [TopologicalSpace A]
    {S : Set A} (p : S) :
    Subtype.val '' {q : S | ConnectedComponents.mk q = ConnectedComponents.mk p} =
      connectedComponentIn S p := by
  rw [connectedComponentIn_eq_image p.property]
  congr 1
  ext q
  exact ConnectedComponents.coe_eq_coe'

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
local notation "traceY" => finiteCutTrace Δ hf F hs hd z hz

/-- A geodesic frontier has zero canonical area on the actual piece. -/
theorem finiteGeodesicPartition_frontier_area_zero {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) : ν (frontier D) = 0 := by
  rw [canonicalArea_apply _ _ (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)]
  refine measure_mono_null ?_ (MarkedCut.cutTrace_area_zero Γ P.family)
  rintro p ⟨q, hq, rfl⟩
  rw [P.frontier_eq] at hq
  obtain ⟨c, hc, hq⟩ := mem_iUnion₂.mp hq
  refine ⟨c, hc, ?_⟩
  rw [← finiteCutTrace_values Δ hf F hs hd z hz c]
  exact ⟨q, hq, rfl⟩

/-- A finite partition whose two actual open sides are connected realizes the
internal common boundary on that same piece. -/
theorem finiteGeodesicPartition_connected_commonBoundary_witness {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D)
    (hD : IsConnected D) (hE : IsConnected (interior Dᶜ)) :
    ∃ W : InternalCommonBoundaryWitness Q,
      range W.curve = (P.family : Set (Classes.Primitive Γ)) ∧
      W.length = P.length ∧ W.area = ENNReal.ofReal (smallerSideArea Γ C D) := by
  classical
  let E := interior Dᶜ
  have hEopen : IsOpen E := isOpen_interior
  have hDE : Disjoint D E := disjoint_compl_right.mono_right interior_subset
  let : PreconnectedSpace C :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn.closure
  let : PreconnectedSpace X := ⟨by
    rw [← (restrictedProjection_surjective Γ C).range_eq]
    exact isPreconnected_range (continuous_restrictedProjection Γ C)⟩
  have hfamily : P.family.Nonempty := by
    by_contra hempty
    have hp := P.frontier_eq
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hp
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty] at hp
    rcases frontier_eq_empty_iff.mp hp with he | he
    · exact hD.nonempty.ne_empty he
    · exact hE.nonempty.ne_empty (by simp [he])
  let e : Fin P.family.card ≃ P.family := by
    simpa only [Fintype.card_coe] using (Fintype.equivFin P.family).symm
  let γ : Fin P.family.card → (Q).model.curves.Primitive := fun i => (e i).val
  have htrace (i : Fin P.family.card) : (Q).model.curves.trace (γ i) = traceY (e i).val := rfl
  have hγfront : (⋃ i, (Q).model.curves.trace (γ i)) = frontier D := by
    rw [P.frontier_eq]
    ext p
    simp only [mem_iUnion, htrace]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(e i).val, (e i).property, hi⟩
    · rintro ⟨c, hc, hp⟩
      exact ⟨e.symm ⟨c, hc⟩, by simpa only [e.apply_symm_apply] using hp⟩
  let S := internalPruningComplement Q γ
  have hS : S = D ∪ E := by
    change {p : X | ∀ i, p ∉ (Q).model.curves.trace (γ i)} = D ∪ E
    have he : (frontier D)ᶜ = D ∪ E := by
      rw [compl_frontier_eq_union_interior, P.isOpen.interior_eq]
    rw [← he, ← hγfront]
    ext p
    simp
  obtain ⟨a, ha⟩ := hD.nonempty
  obtain ⟨b, hb⟩ := hE.nonempty
  let a' : S := ⟨a, hS ▸ Or.inl ha⟩
  let b' : S := ⟨b, hS ▸ Or.inr hb⟩
  let component (v : Bool) : ConnectedComponents S :=
    cond v (ConnectedComponents.mk a') (ConnectedComponents.mk b')
  have hleft : internalPruningSide Q γ (component true) = D :=
    (componentImage_eq_componentIn a').trans
      (componentIn_eq_of_open_union hS P.isOpen hEopen hDE hD ha)
  have hright : internalPruningSide Q γ (component false) = E :=
    (componentImage_eq_componentIn b').trans
      (componentIn_eq_of_open_union (hS.trans (union_comm _ _)) hEopen P.isOpen hDE.symm hE hb)
  have hmap : Function.Bijective component := by
    constructor
    · have hne : component true ≠ component false := by
        intro he
        have hDEeq := hleft.symm.trans ((congrArg (internalPruningSide Q γ) he).trans hright)
        exact Set.disjoint_left.mp hDE ha (hDEeq ▸ ha)
      intro u v he
      cases u <;> cases v
      · rfl
      · exact (hne he.symm).elim
      · exact (hne he).elim
      · rfl
    · intro c
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      have hp : p.val ∈ D ∪ E := hS ▸ p.property
      have hc (v : Bool) (h : p.val ∈ internalPruningSide Q γ (component v)) :
          component v = ConnectedComponents.mk p := by
        obtain ⟨q, hq, he⟩ := h
        exact (show ConnectedComponents.mk q = component v from hq).symm.trans
          (congrArg ConnectedComponents.mk (Subtype.ext he))
      rcases hp with h | h
      · exact ⟨true, hc true (by rw [hleft]; exact h)⟩
      · exact ⟨false, hc false (by rw [hright]; exact h)⟩
  let enum : Bool ≃ ConnectedComponents S := Equiv.ofBijective component hmap
  have hEfront : frontier E = frontier D := by
    have he : E = (closure D)ᶜ := interior_compl
    have hClosure : closure E = Dᶜ := by rw [he, closure_compl, P.regularOpen]
    rw [hEopen.frontier_eq, P.isOpen.frontier_eq, hClosure, he]
    ext p
    simp [and_comm]
  let W : InternalCommonBoundaryWitness Q := {
    size := P.family.card
    nonempty := Finset.card_pos.mpr hfamily
    curve := γ
    simple := fun i s hsi t hti hst => P.simple _ (e i).property hsi hti (by
      have h := congrArg Subtype.val hst
      change ((finiteCutQuotientSurface Δ hf F hs hd z hz).project
        ((finiteCutAxis Δ hf F hs hd z hz (e i).val).axis s)).val =
        ((finiteCutQuotientSurface Δ hf F hs hd z hz).project
          ((finiteCutAxis Δ hf F hs hd z hz (e i).val).axis t)).val at h
      rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
        ((finiteCutAxis Δ hf F hs hd z hz (e i).val).in_domain s),
        finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
        ((finiteCutAxis Δ hf F hs hd z hz (e i).val).in_domain t)] at h
      exact h)
    disjoint := fun i j hij => P.disjoint _ (e i).property _ (e j).property (fun h =>
      hij (e.injective (Subtype.ext h)))
    internal := fun i p hp => (IntrinsicBoundary.mem_intrinsicInterior Δ F z hz hf hs hd p).mpr (by
      have h := P.internal _ (e i).property hp
      rwa [finiteCut_relativeInterior_eq Δ F z hz] at h)
    twoSides := by rw [← Nat.card_congr enum]; simp
    common := by
      intro i c
      have hi := subset_iUnion (fun j => (Q).model.curves.trace (γ j)) i
      rw [hγfront] at hi
      obtain ⟨v, rfl⟩ := hmap.surjective c
      cases v
      · rw [hright, hEfront]; exact hi
      · rw [hleft]; exact hi }
  refine ⟨W, ?_, ?_, ?_⟩
  · ext c
    refine ⟨fun ⟨i, h⟩ => h ▸ (e i).property, fun hc => ⟨e.symm ⟨c, hc⟩, ?_⟩⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
  · change (∑ i, Classes.length Γ (e i).val) = _
    rw [e.sum_comp (fun c => Classes.length Γ c.val), FiniteGeodesicPartition.length]
    exact (Finset.sum_subtype P.family (fun _ => Iff.rfl) (Classes.length Γ)).symm
  · have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr
      (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
    have hEarea : (ν).real E = (ν).real univ - (ν).real D := by
      rw [← measureReal_compl P.isOpen.measurableSet]
      apply Eq.symm
      rw [show Dᶜ = E ∪ frontier D from by
        rw [← frontier_compl D, ← closure_eq_interior_union_frontier, closure_compl,
          P.isOpen.interior_eq]]
      exact le_antisymm (by
        simpa only [measureReal_def, finiteGeodesicPartition_frontier_area_zero Δ hf F hs hd z hz P,
          ENNReal.toReal_zero, add_zero] using measureReal_union_le (μ := ν) E (frontier D))
        (measureReal_mono subset_union_left)
    change (⨅ c : ConnectedComponents S, ν (internalPruningSide Q γ c)) = _
    rw [← enum.surjective.iInf_comp, iInf_bool_eq]
    change ν (internalPruningSide Q γ (component true)) ⊓
      ν (internalPruningSide Q γ (component false)) = _
    rw [hleft, hright, smallerSideArea, ← hEarea]
    have hDreal : ENNReal.ofReal ((ν).real D) = ν D := ENNReal.ofReal_toReal (measure_ne_top ν D)
    have hEreal : ENNReal.ofReal ((ν).real E) = ν E := ENNReal.ofReal_toReal (measure_ne_top ν E)
    rcases le_total ((ν).real D) ((ν).real E) with h | h
    · have hle := ENNReal.ofReal_le_ofReal h
      rw [hDreal, hEreal] at hle
      rw [min_eq_left hle, min_eq_left h, hDreal]
    · have hle := ENNReal.ofReal_le_ofReal h
      rw [hDreal, hEreal] at hle
      rw [min_eq_right hle, min_eq_right h, hEreal]

/-- The exact Step 5 inequality for any finite partition, including when
the geodesic interface is empty. This proof uses the weighted component
selection on the graph of the original components and curves. -/
theorem threshold_mul_smallerSideArea_le_geodesic_length {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D)
    (G : NativeGeodesicPartitionGraph Δ hf F hs hd z hz P)
    {h : ℝ} (hh : 0 ≤ h) (hH : ENNReal.ofReal h ≤ nativeInternalInfimum Δ hf F hs hd z hz) :
    h * smallerSideArea Γ C D ≤ P.length := by
  classical
  let mass (j : Fin G.graph.components) := Measure.real ν (geodesicComplementRegion Δ F z D (G.vertex j))
  let len (j : Fin G.edges) := Classes.length Γ (G.edge j).val
  have hnon (j : Fin G.edges) : 0 ≤ len j := (Classes.length_pos _ _).le
  have hhalf : smallerSideArea Γ C D ≤ Measure.real ν univ / 2 := by
    unfold smallerSideArea
    by_cases hD : Measure.real ν D ≤ Measure.real ν univ / 2
    · exact (min_le_left _ _).trans hD
    · exact (min_le_right _ _).trans (by linarith [lt_of_not_ge hD])
  have hhalf' : vertexMass G.graph mass G.smallerBlock ≤ vertexMass G.graph mass Finset.univ / 2 := by
    rw [G.smallerMass, G.totalMass]
    exact hhalf
  have hbound (U : Finset (Fin G.graph.components))
      (hU : G.graph.ConnectedWithin U) (hUc : G.graph.ConnectedWithin (Finset.univ \ U))
      (hUhalf : vertexMass G.graph mass U ≤ vertexMass G.graph mass Finset.univ / 2) :
      h * vertexMass G.graph mass U ≤ boundaryLength G.graph len U := by
    rw [G.totalMass] at hUhalf
    obtain ⟨A, R, hA, hAc, hCross, hMass⟩ := G.realizeCoarsening U hU hUc hUhalf
    obtain ⟨W, _, hlen, harea⟩ :=
      finiteGeodesicPartition_connected_commonBoundary_witness Δ hf F hs hd z hz R hA hAc
    have hR : R.length = boundaryLength G.graph len U := by
      have hFamily : R.family = (G.graph.crossingEdges U).image (fun e => (G.edge e).val) :=
        Finset.coe_injective (hCross.trans Finset.coe_image.symm)
      unfold FiniteGeodesicPartition.length boundaryLength
      rw [hFamily, Finset.sum_image]
      intro e _ j _ hEq
      exact G.edge.injective (Subtype.ext hEq)
    have ha : 0 ≤ vertexMass G.graph mass U :=
      Finset.sum_nonneg fun j _ => (G.vertex_pos j).le
    have hineq := W.threshold_mul_area_le_length hh hH
    rw [hlen, hR, harea, hMass, ENNReal.toReal_ofReal ha] at hineq
    exact hineq
  have h := partition_bound_of_connected_cuts G.graph G.connected mass len
    G.vertex_pos hnon G.smallerBlock hhalf' h hbound
  rw [G.smallerMass] at h
  apply h.trans
  calc
    _ ≤ ∑ e, len e := by
      unfold boundaryLength
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e _ _ => hnon e)
    _ = P.length := by
      unfold FiniteGeodesicPartition.length
      change (∑ e, Classes.length Γ (G.edge e).val) = _
      rw [G.edge.sum_comp (fun c => Classes.length Γ c.val)]
      exact (Finset.sum_subtype P.family (fun _ => Iff.rfl) (Classes.length Γ)).symm


end WP.Spectral.RelativeGeodesic

