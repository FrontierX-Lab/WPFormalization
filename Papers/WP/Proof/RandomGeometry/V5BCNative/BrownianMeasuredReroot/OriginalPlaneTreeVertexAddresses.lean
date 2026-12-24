import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistinctVisits
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSuccessorModel

/-! The actual spatial contour realizes precisely the original root and
one vertex for each nonempty ordered child address. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

/-- Nonroot vertices listed by their original first visits. -/
def planeNonrootAddresses : PlaneForest → List PlaneAddress
  | .nil => []
  | .node _ children siblings =>
      [0] :: ((planeNonrootAddresses children).map (0 :: ·) ++
        (planeNonrootAddresses siblings).map nextSiblingAddress)

theorem planeNonrootAddresses_length (f : PlaneForest) :
    (planeNonrootAddresses f).length = f.numNodes := by
  induction f with
  | nil => rfl
  | node u l r ihl ihr =>
    simp [planeNonrootAddresses,BinaryTree.numNodes,ihl,ihr]

theorem planeNonrootAddresses_no_root (f : PlaneForest) : [] ∉ planeNonrootAddresses f := by
  induction f with
  | nil => simp [planeNonrootAddresses]
  | node u l r ihl ihr =>
    intro he
    change ([] : PlaneAddress) ∈ [0] :: ((planeNonrootAddresses l).map (0 :: ·) ++
      (planeNonrootAddresses r).map nextSiblingAddress) at he
    rcases List.mem_cons.mp he with hRoot | hChild
    · cases hRoot
    · rcases List.mem_append.mp hChild with hL | hR
      · obtain ⟨a,_,ha⟩ := List.mem_map.mp hL
        exact List.cons_ne_nil _ _ ha
      · obtain ⟨a,ha,h⟩ := List.mem_map.mp hR
        cases a with
        | nil => exact ihr ha
        | cons i a => exact List.cons_ne_nil _ _ h

private theorem sibling_injective : Function.Injective nextSiblingAddress := by
  intro a b h
  cases a with
  | nil => cases b <;> simp_all [nextSiblingAddress]
  | cons i a => cases b <;> simp_all [nextSiblingAddress]

/-- Distinct original nonroot vertices have distinct child paths. -/
theorem planeNonrootAddresses_nodup (f : PlaneForest) : (planeNonrootAddresses f).Nodup := by
  induction f with
  | nil => exact List.nodup_nil
  | node u l r ihl ihr =>
    simp only [planeNonrootAddresses,List.nodup_cons,List.mem_append,List.mem_map,not_or]
    constructor
    · constructor
      · rintro ⟨a,ha,he⟩
        exact planeNonrootAddresses_no_root l ((List.cons.inj he).2 ▸ ha)
      · rintro ⟨a,ha,he⟩
        cases a with
        | nil => exact planeNonrootAddresses_no_root r ha
        | cons i a =>
          have hi := (List.cons.inj he).1
          omega
    · apply List.nodup_append'.mpr
      refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),ihr.map sibling_injective,?_⟩
      intro a ha hb
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨c,hc,he⟩ := List.mem_map.mp hb
      cases c with
      | nil => exact planeNonrootAddresses_no_root r hc
      | cons i c =>
        have hi := (List.cons.inj he).1
        omega

theorem planeVertexAddresses_nodup (f : PlaneForest) :
    ([] :: planeNonrootAddresses f).Nodup :=
  List.nodup_cons.mpr ⟨planeNonrootAddresses_no_root f,planeNonrootAddresses_nodup f⟩

private theorem root_or_childAddress (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) :
    e.source ∈ [] :: planeNonrootAddresses f ∧ e.target ∈ [] :: planeNonrootAddresses f := by
  induction f generalizing e with
  | nil => simp [planeContour] at he
  | node u l r ihl ihr =>
    have hL (a : PlaneAddress) (ha : a ∈ [] :: planeNonrootAddresses l) :
        0::a ∈ [] :: planeNonrootAddresses (.node u l r) := by
      simp only [planeNonrootAddresses,List.mem_cons,List.mem_append,List.mem_map]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨a,ha,rfl⟩))
    have hR (a : PlaneAddress) (ha : a ∈ [] :: planeNonrootAddresses r) :
        nextSiblingAddress a ∈ [] :: planeNonrootAddresses (.node u l r) := by
      simp only [planeNonrootAddresses,List.mem_cons,List.mem_append,List.mem_map]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨a,ha,rfl⟩))
    simp only [planeContour,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at he
    rcases he with ((rfl | ⟨d,hd,rfl⟩) | rfl) | ⟨d,hd,rfl⟩
    · simp [planeNonrootAddresses]
    · exact ⟨hL _ (ihl d hd).1,hL _ (ihl d hd).2⟩
    · simp [planeNonrootAddresses]
    · exact ⟨hR _ (ihr d hd).1,hR _ (ihr d hd).2⟩

private theorem planeNonrootAddress_departure (f : PlaneForest) (a : PlaneAddress)
    (ha : a ∈ planeNonrootAddresses f) :
    ∃ e ∈ planeContour f, e.source = a := by
  induction f generalizing a with
  | nil => simp [planeNonrootAddresses] at ha
  | node u l r ihl ihr =>
    simp only [planeNonrootAddresses,List.mem_cons,List.mem_append,List.mem_map] at ha
    rcases ha with rfl | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩
    · exact ⟨⟨[0],[],D⟩,by simp [planeContour],rfl⟩
    · obtain ⟨e,he,rfl⟩ := ihl b hb
      exact ⟨e.mapAddress (0 :: ·),by simp only [planeContour,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false,List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨e,he,rfl⟩)),rfl⟩
    · obtain ⟨e,he,rfl⟩ := ihr b hb
      exact ⟨e.mapAddress nextSiblingAddress,by simp only [planeContour,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false,List.mem_map]; exact Or.inr ⟨e,he,rfl⟩,rfl⟩

/-- The actual source addresses of an occupied classical contour are
precisely the root and the occupied nonroot child paths. -/
theorem planeContour_source_iff (f : PlaneForest) (hPos : 0 < (planeContour f).length)
    (a : PlaneAddress) :
    a ∈ (planeContour f).map PlaneContourVisit.source ↔
      a ∈ [] :: planeNonrootAddresses f := by
  rw [List.mem_map]
  refine ⟨?_,?_⟩
  · rintro ⟨e,he,rfl⟩
    exact (root_or_childAddress f e he).1
  · intro ha
    rcases List.mem_cons.mp ha with rfl | ha
    · cases f with
      | nil => simp [planeContour] at hPos
      | node u l r => exact ⟨⟨[],[0],U⟩,by simp [planeContour],rfl⟩
    · exact planeNonrootAddress_departure f a ha

/-- The actual vertices, including the root, are the uniquely addressed
vertices of the same input plane tree. -/
def planeSpatialVertexAddressEquiv (t : BinaryTree (Fin 3)) (z : ℤ)
    (hPos : 0 < (originalPlaneSpatialContour t z).length) :
    PlaneSpatialVertex t z ≃
      {a : PlaneAddress // a ∈ [] :: planeNonrootAddresses (BinaryTree.map (fun _ => ()) t)} := by
  let f := BinaryTree.map (fun _ => ()) t
  let W := originalPlaneSpatialContour t z
  have hMap : W.map SpatialPlaneContourVisit.visit = planeContour f :=
    originalPlaneSpatialContour_forget t z
  have hLen : 0 < (planeContour f).length := by
    rw [←hMap,List.length_map]
    exact hPos
  let address : PlaneSpatialVertex t z → {a : PlaneAddress // a ∈ [] :: planeNonrootAddresses f} :=
    fun v => ⟨v.val.1,(planeContour_source_iff f hLen v.val.1).mp (by
      obtain ⟨e,he,hEq⟩ := List.mem_map.mp v.property
      have he' : e.visit ∈ planeContour f := hMap ▸ List.mem_map.mpr ⟨e,he,rfl⟩
      exact List.mem_map.mpr ⟨e.visit,he',congrArg Prod.fst hEq⟩)⟩
  refine Equiv.ofBijective address ⟨?_,?_⟩
  · intro x y he
    exact planeSpatialVertex_address_injective t z (congrArg Subtype.val he)
  · intro a
    obtain ⟨d,hd,hEq⟩ := List.mem_map.mp ((planeContour_source_iff f hLen a.val).mpr a.property)
    rw [←hMap] at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    refine ⟨⟨(e.visit.source,e.sourceLabel),List.mem_map.mpr ⟨e,he,rfl⟩⟩,Subtype.ext hEq⟩

/-- At positive size the original labelled input has one vertex
more than its number of marked edges. -/
theorem originalPlaneLabelledTree_vertex_card {n : ℕ} (hn : 0 < n) (q : PlaneLabelledTree n) :
    Nat.card (PlaneSpatialVertex (originalPlaneSpatialTree q) 0) = n+1 := by
  have h := (originalPlaneLabelledTreeContour hn q).size_pos
  rw [Nat.card_congr (planeSpatialVertexAddressEquiv _ _ h)]
  rw [originalPlaneSpatialTree_forget]
  let l := [] :: planeNonrootAddresses q.1.val.toTree
  let s := l.toFinset
  let e : {a : PlaneAddress // a ∈ l} ≃ s :=
    ⟨fun a => ⟨a.val,List.mem_toFinset.mpr a.property⟩,
      fun a => ⟨a.val,List.mem_toFinset.mp a.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup]
  · rw [List.length_cons,planeNonrootAddresses_length,DyckWord.numNodes_toTree,q.1.property]
  · exact planeVertexAddresses_nodup _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
