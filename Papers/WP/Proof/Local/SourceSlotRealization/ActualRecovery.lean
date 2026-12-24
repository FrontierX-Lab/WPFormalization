import Papers.WP.Proof.Local.SourceSlotRealization.Actual

/-! Exact recovery on the ACTUAL cut after all allowed individual side flips.
No vertex rigidity, suppression of loops, or finite symmetry cancellation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v w z
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local WP.V5.ActualCutFibres
open WP.V5.Stage1.RootedClasses
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {k g n : ℕ} (p : SlotPattern k) (h : Fin (Fintype.card (Vertex p))→ℕ)
  (o : RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n))
local notation "c" => rootVertex (skeleton p) {root p} h o (root p)
local notation "I" => selectedIsomorphism T (skeleton p) {root p} h o
local notation "D" => CutSkeleton.cutData (skeleton p) (selectedGenus T (skeleton p) {root p} h o)
  (selectedCusps T (skeleton p) {root p} h o)
local notation "L" => labData p (selectedGenus T (skeleton p) {root p} h o)
  (selectedCusps T (skeleton p) {root p} h o)
local notation "A" => actualLab T p h o

lemma actual_self_iff (e : Fin (Fintype.card p.Edge)) :
    (∀b:Fin 2,(T.cut o.val).edgeVertex (e,b)=c)↔∀b:Fin 2,(D).edgeVertex (e,b)=root p := by
  have hr : (I).vertexEquiv c=root p:=(I).vertexEquiv.apply_symm_apply _
  constructor
  · intro hs b
    let d : Fin 2:=if (I).flip e then b.rev else b
    have hd : (if (I).flip e then d.rev else d)=b := by
      cases hf:(I).flip e <;> simp only [d,hf,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
    have he:=(I).edge_eq e d
    rw [hs d,hr,hd] at he
    exact he.symm
  · intro hs b
    apply (I).vertexEquiv.injective
    rw [hr,(I).edge_eq]
    exact hs _

lemma actual_pairFiber_eq (e : Fin (Fintype.card p.Edge)) :
    CutSlot.pairFiber (T.cut o.val) c A e=CutSlot.pairFiber D (root p) L e := by
  ext i
  rw [CutSlot.mem_pairFiber,CutSlot.mem_pairFiber]
  change (A i).val.1=e↔(L i).val.1=e
  rw [actualLab_edge]

lemma actual_pairs_original : CutSlot.pairs (T.cut o.val) c A=p.pairs := by
  have he : CutSlot.selfEdges (T.cut o.val) c=CutSlot.selfEdges D (root p) := by
    ext e
    rw [CutSlot.mem_selfEdges,CutSlot.mem_selfEdges]
    exact actual_self_iff T p h o e
  have hf : CutSlot.pairFiber (T.cut o.val) c A=CutSlot.pairFiber D (root p) L :=
    funext (actual_pairFiber_eq T p h o)
  unfold CutSlot.pairs
  rw [he,hf]
  exact pairs_original p _ _

lemma actual_opposite_transport (i : Fin k) :
    (I).vertexEquiv (CutSlot.oppositeVertex (T.cut o.val) c A i)=
      CutSlot.oppositeVertex D (root p) L i := by
  let q:=(A i).val
  have hl:=actualLab_halfEdge T p h o i
  unfold CutSlot.oppositeVertex
  rw [(I).edge_eq,←hl]
  change (D).edgeVertex (q.1,if (I).flip q.1 then q.2.rev.rev else q.2.rev)=
    (D).edgeVertex (q.1,(if (I).flip q.1 then q.2.rev else q.2).rev)
  cases hf:(I).flip q.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]

lemma actual_outerFiber_eq (v : Fin (T.cut o.val).components) :
    CutSlot.outerFiber (T.cut o.val) c A v=CutSlot.outerFiber D (root p) L ((I).vertexEquiv v) := by
  ext i
  rw [CutSlot.mem_outerFiber,CutSlot.mem_outerFiber]
  constructor
  · intro hi
    exact (actual_opposite_transport T p h o i).symm.trans (congrArg (I).vertexEquiv hi)
  · intro hi
    apply (I).vertexEquiv.injective
    exact (actual_opposite_transport T p h o i).trans hi

lemma actual_blocks_original : CutSlot.blocks (T.cut o.val) c A=p.blocks := by
  have hBlocks : CutSlot.blocks (T.cut o.val) c A=CutSlot.blocks D (root p) L := by
    ext b
    have hr : (I).vertexEquiv c=root p:=(I).vertexEquiv.apply_symm_apply _
    constructor
    · intro hb
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hne,hn⟩:=(CutSlot.mem_outsideVertices (T.cut o.val) c A v).mp hv
      refine Finset.mem_image.mpr ⟨(I).vertexEquiv v,?_,(actual_outerFiber_eq T p h o v).symm⟩
      apply (CutSlot.mem_outsideVertices D (root p) L _).mpr
      refine ⟨?_,?_⟩
      · exact fun he=>hne ((I).vertexEquiv.injective (he.trans hr.symm))
      · rwa [←actual_outerFiber_eq T p h o v]
    · intro hb
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hne,hn⟩:=(CutSlot.mem_outsideVertices D (root p) L v).mp hv
      let w:=(I).vertexEquiv.symm v
      have hw : (I).vertexEquiv w=v:=(I).vertexEquiv.apply_symm_apply v
      refine Finset.mem_image.mpr ⟨w,?_,?_⟩
      · apply (CutSlot.mem_outsideVertices (T.cut o.val) c A w).mpr
        refine ⟨?_,?_⟩
        · exact fun he=>hne (hw.symm.trans ((congrArg (I).vertexEquiv he).trans hr))
        · rwa [actual_outerFiber_eq T p h o w,hw]
      · rw [actual_outerFiber_eq,hw]
  exact hBlocks.trans (blocks_original p _ _)

theorem actual_exterior : ∃i:Fin k,CutSlot.oppositeVertex (T.cut o.val) c A i≠c := by
  obtain ⟨i,hi⟩:=source_exterior p (selectedGenus T (skeleton p) {root p} h o)
    (selectedCusps T (skeleton p) {root p} h o)
  refine ⟨i,?_⟩
  intro he
  have hx:=actual_opposite_transport T p h o i
  rw [he] at hx
  exact hi (hx.symm.trans ((I).vertexEquiv.apply_symm_apply _))

/-- The actual selected root has EXACTLY the original source SlotPattern. -/
theorem actual_pattern_recovered :
    CutSlot.toSlotPattern (T.cut o.val) c A (actual_exterior T p h o)=p := by
  apply slotPattern_ext
  · exact actual_pairs_original T p h o
  · exact actual_blocks_original T p h o

end WP.V5.SourceSlotRealization
