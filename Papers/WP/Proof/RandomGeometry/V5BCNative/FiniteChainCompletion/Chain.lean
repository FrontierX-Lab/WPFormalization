import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteChainCompletion.Region

/-! Every finite original chain lies in one genuine strict finite completion;
all its literal edge/fold identifications and segment costs are unchanged. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped ENNReal
namespace WP.V5.Brownian.BC.FiniteChainCompletion
open Common VertexRoot FirstCut HeadBlob RootForestEdges CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma fold_at (c : Code) (v u : Vertex c) (z q : Triangle) :
    FoldSideGlue c (v,z) (u,q) ↔ v=u ∧ ∃ t : ℝ,IsLeaf c v ∧ z=triangleSide 1 t ∧ q=triangleSide 2 (-t) := by
  constructor
  · rintro ⟨a,t,ha,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    exact ⟨hu.symm,t,ha,hz,hq⟩
  · rintro ⟨rfl,t,hl,hz,hq⟩
    exact ⟨v,t,hl,Prod.ext rfl hz,Prod.ext rfl hq⟩

lemma actual_tree_glue (w : Spine 0) (h : ℕ) (v u : BoundedVertex (.inr w) h) (z q : Triangle) :
    TreeSideGlue (.inl (completion w h)) (intoFinite w h v,z) (intoFinite w h u,q) ↔
      TreeSideGlue (.inr w) (v.val,z) (u.val,q) := by
  have hpair (j k : Fin 3) := paired_address_congr (.inl (completion w h)) (.inr w)
    (intoFinite w h v) (intoFinite w h u) v.val u.val rfl rfl j k
  constructor
  · rintro ⟨a,b,j,k,t,hp,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    subst b
    refine ⟨v.val,u.val,j,k,t,(hpair j k).mp hp,Prod.ext rfl hz,?_⟩
    rw [actual_intoFinite_centres,actual_intoFinite_centres] at hq
    exact Prod.ext rfl hq
  · rintro ⟨a,b,j,k,t,hp,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    subst b
    refine ⟨intoFinite w h v,intoFinite w h u,j,k,t,(hpair j k).mpr hp,Prod.ext rfl hz,?_⟩
    rw [actual_intoFinite_centres,actual_intoFinite_centres]
    exact Prod.ext rfl hq

lemma actual_fold_glue (w : Spine 0) (h : ℕ) (v u : BoundedVertex (.inr w) h) (z q : Triangle) :
    FoldSideGlue (.inl (completion w h)) (intoFinite w h v,z) (intoFinite w h u,q) ↔
      FoldSideGlue (.inr w) (v.val,z) (u.val,q) := by
  rw [fold_at,fold_at]
  have he : intoFinite w h v=intoFinite w h u ↔ v.val=u.val := by
    constructor
    · intro he
      exact congrArg Subtype.val (actual_intoFinite_injective w h he)
    · intro he
      exact congrArg (intoFinite w h) (Subtype.ext he)
  rw [he]
  simp only [IsLeaf,(actual_intoFinite_data w h v).1]

lemma actual_symmetric_glue (w : Spine 0) (h : ℕ) (v u : BoundedVertex (.inr w) h) (z q : Triangle) :
    (GluePair (.inl (completion w h)) (intoFinite w h v,z) (intoFinite w h u,q) ∨
      GluePair (.inl (completion w h)) (intoFinite w h u,q) (intoFinite w h v,z)) ↔
      (GluePair (.inr w) (v.val,z) (u.val,q) ∨ GluePair (.inr w) (u.val,q) (v.val,z)) := by
  rw [symmetric_gluePair_iff,symmetric_gluePair_iff,actual_tree_glue,actual_fold_glue,actual_fold_glue]

lemma actual_link (w : Spine 0) (h : ℕ) (v u : BoundedVertex (.inr w) h) (z q : Triangle) :
    linkCost (.inr w) (v.val,z) (u.val,q)=
      linkCost (.inl (completion w h)) (intoFinite w h v,z) (intoFinite w h u,q) := by
  classical
  have hg := (actual_symmetric_glue w h v u z q).symm
  have he : v.val=u.val ↔ intoFinite w h v=intoFinite w h u := by
    constructor
    · intro he
      exact congrArg (intoFinite w h) (Subtype.ext he)
    · intro he
      exact congrArg Subtype.val (actual_intoFinite_injective w h he)
  unfold linkCost
  rw [if_congr hg rfl rfl]
  simp only [he]

/-- ALL n, arbitrary finite chains, including n=0. The finite object is the
actual strict tree with exactly the same visited addresses and H2 points. -/
theorem actual_finite_chain_completion (w : Spine 0) (H n : ℕ) (p : Fin (n+1) → RawPoint (.inr w)) :
    ∃ h : ℕ, ∃ q : Fin (n+1) → RawPoint (.inl (completion w h)),
      H≤h ∧ StrictAdmissible 0 (completion w h).1 (completion w h).2 ∧
      (∀ i,(q i).1.val=(p i).1.val ∧ (q i).2=(p i).2) ∧
      (∑ i : Fin n,linkCost (.inr w) (p i.castSucc) (p i.succ))=
        ∑ i : Fin n,linkCost (.inl (completion w h)) (q i.castSucc) (q i.succ) := by
  let depth : Fin (n+1) → ℕ := fun i => ((p i).1.val.map List.length).getD 0
  let h := H+Finset.univ.sup depth+1
  have hb (i : Fin (n+1)) (a : List Bool) (ha : (p i).1.val=some a) : a.length<h := by
    have hh : depth i≤Finset.univ.sup depth := Finset.le_sup (Finset.mem_univ i)
    have he : depth i=a.length := by simp only [depth,ha,Option.map_some,Option.getD_some]
    rw [he] at hh
    dsimp only [h]
    omega
  let b (i : Fin (n+1)) : BoundedVertex (.inr w) h := ⟨(p i).1,hb i⟩
  let q (i : Fin (n+1)) : RawPoint (.inl (completion w h)) := (intoFinite w h (b i),(p i).2)
  refine ⟨h,q,by dsimp only [h];omega,actual_completion_strict w h,?_,?_⟩
  · intro i
    exact ⟨rfl,rfl⟩
  · exact Finset.sum_congr rfl (fun i _ => actual_link w h (b i.castSucc) (b i.succ) _ _)

end WP.V5.Brownian.BC.FiniteChainCompletion
