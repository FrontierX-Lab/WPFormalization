import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCompetitorExtension
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeEndpointIncidence
import Papers.WP.Proof.RandomGeometry.PantsCutIsomorphism
import Papers.WP.Proof.Critical.PantsClusterSupportRefinement
import Papers.WP.Proof.Critical.OriginalIntersections.CutGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Stage1.CutNeighborhood WP.V5.Critical.DisjointPants
open WP.External.ShortIntrinsicRegionGeometry
open scoped Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k m : ℕ} (o : T.Orbit g n k) (p : T.Orbit g n m)
  (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (τ : Fin m → H.Primitive g n X) (hτ : T.orbitMem p X τ)

local notation "B" => A.model g n X
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q'" => CutComponentRealization.piece (Cuts.cut p X τ hτ)

/-- An identified retained leaf preserves its actual core even when the
fine cut has other cuffs of arbitrary types. -/
theorem moving_edge_marked_leaf_physical_core_eq_of_local_leaf
    (hg : 1 ≤ g) (ι : Fin k → Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) (v : Fin (T.cut p).components) (hv : PantsLeafData (T.cut p) (ι i) v) :
    ((Q' v).point '' intrinsicInterior (Q' v).model =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) ∧
    range (Q' v).point = range (Q (leaf i)).point := by
  let U := (Q' v).point '' intrinsicInterior (Q' v).model
  let D (j : Fin k) := (Q (leaf j)).point '' intrinsicInterior (Q (leaf j)).model
  have hCut : U ⊆ cutComplement A κ := by
    intro x hx j hj
    have hFine : x ∈ cutComplement A τ := by
      change x ∈ (Q' v).point '' intrinsicInterior (Q' v).model at hx
      rw [(Cuts.cut p X τ hτ).image_eq] at hx
      exact hx.choose
    exact hFine (ι j) (by rwa [hRead])
  have hFront : frontier U = (B).curves.trace (A.primitiveEquiv g n X (κ i)) := by
    rw [← hRead i]
    change frontier ((Q' v).point '' intrinsicInterior (Q' v).model) = _
    let Q₀ := Q' v
    have hBound : Q₀.model.boundaries = 1 :=
      actual_pants_leaf_one_boundary A T AC Cuts p X τ hτ (ι i) v hv
    let a : Fin Q₀.model.boundaries := ⟨0,by omega⟩
    rw [intrinsic_single_boundary_frontier Q₀ (Cuts.region p X τ hτ v) hBound a,
      (Cuts.cut p X τ hτ).boundary_eq]
    have hSide := ((Cuts.cut p X τ hτ).halfSideEquiv v a).property
    let e := ((Cuts.cut p X τ hτ).halfSideEquiv v a).val
    have hInc : (T.cut p).edgeVertex (e.1,0)=v ∨ (T.cut p).edgeVertex (e.1,1)=v := by
      change (T.cut p).edgeVertex e = v at hSide
      rcases e with ⟨j,b⟩
      fin_cases b
      · exact Or.inl hSide
      · exact Or.inr hSide
    rw [(pantsLeaf_edge_iff (T.cut p) (ι i) v hv e.1).mp hInc]
  have hNonempty : U.Nonempty :=
    (WP.V5.Stage1.OriginalIntersections.cut_piece_intrinsicInterior_nonempty
      (Cuts.cut p X τ hτ) v).image _
  obtain ⟨c,hImage,_⟩ := open_region_eq_actual_cut_piece (Cuts.cut o X κ hκ) U
    (Q' v).image_open (Q' v).image_connected hNonempty hCut
    (fun x hx => mem_iUnion.mpr ⟨i,hFront.subset hx⟩)
  have hActualPants := actual_pants_leaf_hasPantsTopology A T AC Cuts p X τ hτ
    (ι i) v hv
  obtain ⟨e⟩ := (Cuts.cut_completion p X τ hτ v o κ hκ).completion c hImage
  have hcPants := (sameImageCompletion_hasPantsTopology_iff e).mp hActualPants
  obtain ⟨j,hj⟩ := actual_pants_component_is_leaf A T AC (Cuts.cut o X κ hκ)
    (Cuts.pantsType o X κ hκ) hg leaf hleaf i c hcPants
  have hD : U = D j := hImage.trans
    (congrArg (fun q => (Q q).point '' intrinsicInterior (Q q).model) hj)
  have hDFront : frontier (D j) = (B).curves.trace (A.primitiveEquiv g n X (κ j)) := by
    change frontier ((Q (leaf j)).point '' intrinsicInterior (Q (leaf j)).model) = _
    rw [← intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf j))]
    exact actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf j
  have hjEq : i = j := by
    by_contra hne
    have hDis := (AC.disjoint_iff g n X (κ i) (κ j)
      ((T.orbit_injective o X κ hκ).ne hne)).mp (T.orbit_disjoint o X κ hκ i j hne)
    obtain ⟨x,hx⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty B (A.primitiveEquiv g n X (κ i))
    exact Set.disjoint_left.mp hDis hx
      ((hFront.symm.trans ((congrArg frontier hD).trans hDFront)).subset hx)
  have hEq : U = D i := hjEq.symm ▸ hD
  refine ⟨hEq,?_⟩
  rw [intrinsic_point_range_eq_closure_interior _ (Cuts.region p X τ hτ v),
    intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf i))]
  exact congrArg closure hEq

/-- A retained two-cusp leaf has the same actual closed carrier and
open interior even after the disjoint competing waist is inserted.
The identification uses the actual component partition of the coarser
cut and the one labeled frontier of the finer leaf. -/
theorem moving_edge_marked_leaf_physical_core_eq_after_refinement
    (hg : 1 ≤ g) (ι : Fin k → Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (pLeaf : Fin m → Fin (T.cut p).components) (hpLeaf : ∀ i, PantsLeafData (T.cut p) i (pLeaf i))
    (i : Fin k) :
    ((Q' (pLeaf (ι i))).point '' intrinsicInterior (Q' (pLeaf (ι i))).model =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) ∧
    range (Q' (pLeaf (ι i))).point = range (Q (leaf i)).point := by
  exact moving_edge_marked_leaf_physical_core_eq_of_local_leaf A T AC Cuts o p X κ hκ τ hτ
    hg ι hRead leaf hleaf i (pLeaf (ι i)) (hpLeaf (ι i))

/-- The actual augmented cut preserves every old marked pants, both as an
open core and as the completed physical carrier. Other new curves may
have arbitrary topological types. -/
theorem moving_edge_marked_leaf_preserved_in_actual_augmentation
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) :
    ∃ v : Fin (T.cut p).components,
      (∀ w, R.vertexMap w = leaf i ↔ w = v) ∧ PantsLeafData (T.cut p) (ι i) v ∧
      (T.cut p).cuspSet {v} = (T.cut o).cuspSet {leaf i} ∧
      (Q' v).point '' intrinsicInterior (Q' v).model =
        (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model ∧
      range (Q' v).point = range (Q (leaf i)).point := by
  obtain ⟨v,hFiber,hV,hC⟩ := moving_witness_pants_leaf_unchanged R
    (T.cut_stable p) i (leaf i) (hleaf i)
  have hPhysical := moving_edge_marked_leaf_physical_core_eq_of_local_leaf A T AC Cuts
    o p X κ hκ τ hτ hg ι hRead leaf hleaf i v hV
  exact ⟨v,hFiber,hV,hC,hPhysical⟩


/-- An actual connected approach to the exterior side of a retained waist
belongs to the refined component incident to that same waist, lying over
the original root. This conclusion uses the retained physical old leaf
and holds regardless of the types of the inserted curves. -/
theorem moving_edge_actual_augmented_root_incidence
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) (S : Set (B).surface.Point) (hS : S.Nonempty)
    (hConn : IsPreconnected S) (hFine : S ⊆ cutComplement A τ)
    (hContact : (closure S ∩ (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty)
    (hOutside : ¬ S ⊆ (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) :
    ∃ (v : Fin (T.cut p).components) (b : Fin 2),
      S ⊆ (Q' v).point '' intrinsicInterior (Q' v).model ∧
      (T.cut p).edgeVertex (ι i,b) = v ∧ R.vertexMap v = pantsLeafRoot (T.cut o) leaf i := by
  obtain ⟨v,⟨hSc,hInc⟩,_⟩ := moving_edge_contact_actual_half_side A T AC Cuts p X τ hτ
    S hS hConn hFine
  have hFineContact : (closure S ∩ (B).curves.trace (A.primitiveEquiv g n X (τ (ι i)))).Nonempty := by
    rw [hRead]
    exact hContact
  obtain ⟨b,hb⟩ := hInc (ι i) hFineContact
  obtain ⟨w,hFiber,_,_,hCore,_⟩ :=
    moving_edge_marked_leaf_preserved_in_actual_augmentation A T AC Cuts o p X κ hκ τ hτ
      hg ι hRead R leaf hleaf i
  have hNotLeaf : R.vertexMap v ≠ leaf i := by
    intro hv
    have hvw := (hFiber v).mp hv
    apply hOutside
    rwa [← hCore, ← hvw]
  let a : Fin 2 := if R.flip i then b.rev else b
  have hCoarse : (T.cut o).edgeVertex (i,a) = R.vertexMap v := by
    cases hflip : R.flip i <;> simpa [a,hflip,hb] using R.edge_eq i a
  refine ⟨v,b,hSc,hb,?_⟩
  rcases pantsLeaf_endpoints (T.cut o) leaf hleaf i with h | h
  · rcases (Fin.eq_zero_or_eq_succ a) with ha | ⟨a,ha⟩
    · rw [ha] at hCoarse
      exact hCoarse.symm.trans h.1
    · rw [Subsingleton.elim a 0] at ha
      rw [ha] at hCoarse
      exact (hNotLeaf (hCoarse.symm.trans h.2)).elim
  · rcases (Fin.eq_zero_or_eq_succ a) with ha | ⟨a,ha⟩
    · rw [ha] at hCoarse
      exact (hNotLeaf (hCoarse.symm.trans h.1)).elim
    · rw [Subsingleton.elim a 0] at ha
      rw [ha] at hCoarse
      exact hCoarse.symm.trans h.2

/-- A genuine exterior arc which stays in the augmented cut approaches
both retained old labels at the very same actual refined vertex. -/
theorem moving_edge_actual_augmented_connecting_incidence
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (a : ℝ → (B).surface.Point) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : a '' Ioo 0 ℓ ⊆ cutComplement A τ)
    (i j : Fin k) (hi : a 0 ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hj : a ℓ ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hOutside : ¬ a '' Ioo 0 ℓ ⊆ (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) :
    ∃ (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      a '' Ioo 0 ℓ ⊆ (Q' v).point '' intrinsicInterior (Q' v).model ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ R.vertexMap v = pantsLeafRoot (T.cut o) leaf i := by
  have hS := (nonempty_Ioo.mpr hℓ).image a
  have hConn : IsPreconnected (a '' Ioo 0 ℓ) := isPreconnected_Ioo.image a ha.continuousOn
  have hStart : (0:ℝ) ∈ closure (Ioo 0 ℓ) := by
    rw [closure_Ioo hℓ.ne]
    exact ⟨le_rfl,hℓ.le⟩
  have hi' : a 0 ∈ (B).curves.trace (A.primitiveEquiv g n X (τ (ι i))) := by rwa [hRead]
  have hj' : a ℓ ∈ (B).curves.trace (A.primitiveEquiv g n X (τ (ι j))) := by rwa [hRead]
  obtain ⟨v,b₀,hSc,hb₀,hRoot⟩ := moving_edge_actual_augmented_root_incidence
    A T AC Cuts o p X κ hκ τ hτ hg ι hRead R leaf hleaf i (a '' Ioo 0 ℓ)
    hS hConn hArc ⟨a 0,mem_closure_image ha.continuousAt hStart,hi⟩ hOutside
  obtain ⟨v',_,b₁,hSc',_,hb₁,_⟩ := moving_edge_connecting_arc_actual_endpoint_incidences
    A T AC Cuts p X τ hτ a ha ℓ hℓ hArc (ι i) (ι j) hi' hj'
  obtain ⟨_,_,hUnique⟩ := cut_realization_unique_piece (Cuts.cut p X τ hτ)
    (a '' Ioo 0 ℓ) hS hConn hArc
  have hv : v' = v := (hUnique v' hSc').trans ((hUnique v hSc).symm)
  refine ⟨v,b₀,b₁,hSc,hb₀,hb₁.trans hv,?_,hRoot⟩
  intro hij he
  exact hij (ι.injective (congrArg Prod.fst he))

/-- Each initial exterior approach already has the actual retained
half-side in the augmented cut. Only the initial arc is needed here,
so no avoidance of the new curves along the remaining arc is presumed. -/
theorem moving_edge_actual_augmented_initial_incidence
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) (a : ℝ → (B).surface.Point) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hi : a 0 ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, a t ∉ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hOutside : ∀ t ∈ Ioo 0 ℓ, a t ∉ (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) :
    ∃ (ε : ℝ) (v : Fin (T.cut p).components) (b : Fin 2),
      0 < ε ∧ ε ≤ ℓ ∧ a '' Ioo 0 ε ⊆ (Q' v).point '' intrinsicInterior (Q' v).model ∧
      (T.cut p).edgeVertex (ι i,b) = v ∧ R.vertexMap v = pantsLeafRoot (T.cut o) leaf i := by
  let C (e : Fin m) := (B).curves.trace (A.primitiveEquiv g n X (τ e))
  let V := ⋂ e ∈ Finset.univ.erase (ι i), (C e)ᶜ
  have hV : IsOpen V := isOpen_biInter_finset fun e _ =>
    (primitive_trace_isCompact B (A.primitiveEquiv g n X (τ e))).isClosed.isOpen_compl
  have hA : a 0 ∈ C (ι i) := by
    simpa only [C,hRead] using hi
  have hA' : (0 : ℝ) ∈ a ⁻¹' V := by
    simp only [mem_preimage, V, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_compl_iff]
    intro e he h
    have hDis := (AC.disjoint_iff g n X (τ (ι i)) (τ e) ((T.orbit_injective p X τ hτ).ne he.symm)).mp
      (T.orbit_disjoint p X τ hτ (ι i) e he.symm)
    exact Set.disjoint_left.mp hDis hA h
  obtain ⟨d, hd, hBall⟩ := Metric.isOpen_iff.mp (hV.preimage ha) 0 hA'
  let ε := min d ℓ
  have hε : 0 < ε := lt_min hd hℓ
  have hεℓ : ε ≤ ℓ := min_le_right _ _
  have hS := (nonempty_Ioo.mpr hε).image a
  have hConn : IsPreconnected (a '' Ioo 0 ε) := isPreconnected_Ioo.image a ha.continuousOn
  have hFine : a '' Ioo 0 ε ⊆ cutComplement A τ := by
    rintro _ ⟨t,ht,rfl⟩ e he
    by_cases h : e = ι i
    · exact hAvoid t ⟨ht.1,ht.2.trans_le hεℓ⟩ (by simpa only [h,hRead] using he)
    · have htd : t < d := ht.2.trans_le (min_le_left _ _)
      have htV := hBall (Metric.mem_ball.mpr (by rwa [Real.dist_eq,sub_zero,abs_of_pos ht.1]))
      change a t ∈ V at htV
      exact (mem_iInter.mp (mem_iInter.mp htV e) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)) he
  have hStart : (0:ℝ) ∈ closure (Ioo 0 ε) := by
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl,hε.le⟩
  have hNotLeaf : ¬ a '' Ioo 0 ε ⊆ (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model := by
    intro hs
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hε
    exact hOutside t ⟨ht.1,ht.2.trans_le hεℓ⟩ (hs ⟨t,ht,rfl⟩)
  obtain ⟨v,b,hSc,hb,hRoot⟩ := moving_edge_actual_augmented_root_incidence
    A T AC Cuts o p X κ hκ τ hτ hg ι hRead R leaf hleaf i (a '' Ioo 0 ε)
    hS hConn hFine ⟨a 0,mem_closure_image ha.continuousAt hStart,hi⟩ hNotLeaf
  exact ⟨ε,v,b,hε,hεℓ,hSc,hb,hRoot⟩

end WP.V5.Stage1.LeafNeighborhood
