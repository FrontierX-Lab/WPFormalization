import Papers.WP.Proof.Critical.TrueCutExpectation.Weights
import Papers.WP.Proof.Critical.CutMarkedFamilyIndex
import Papers.WP.Proof.Critical.CutBoundedFamilyRate

/-! OWN purely numerical catalogue cover. Roots retain their individual
component labels; no tuple membership or weak actual piece is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.TrueCutExpectation
open Set WP.External WP.Critical WP.Critical.CutGraphOrbits
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

abbrev ComplexIndex := BadCutOrbitIndex T g n r ⊕ MarkedCutOrbitIndex T g n r

def complexOrbit (j : ComplexIndex T (g:=g) (n:=n) (r:=r)) : T.Orbit g n r :=
  j.elim (fun b=>b.2.2.2.val.val) (fun b=>b.2.2.2.val.val)

/-- Every bounded true-type scalar root has an explicit bad/marked graph
cover, using only the existing exact genus/cusp/half-side arithmetic. -/
theorem exists_complex_index (C : ℝ) (hr : 1≤r) (hg : r+Nat.ceil C+3≤g)
    (o : T.Orbit g n r) (c : NumericBadRoot (T.cut o) C) :
    ∃j : ComplexIndex T (g:=g) (n:=n) (r:=r),complexOrbit T j=o := by
  let D:=T.cut o
  have hconn:=T.cut_connected o
  have hQ:=CutGraphData.components_le_twice_edges D hr hconn
  have hQpos:=CutGraphData.components_pos_of_connected D hconn
  have hc:=CutGraphData.canonicalPartition_counts_le D
  let q : {q : Fin (2*r+1) // 1≤q.val}:=⟨⟨D.components,by omega⟩,hQpos⟩
  let S : {S : CutSkeleton r q.val.val // S.Connected}:=
    ⟨CutGraphData.actualSkeleton D,CutGraphData.actualSkeleton_connected D hconn⟩
  let p : Fin (q.val.val+1)×(Fin (q.val.val+1)×Fin (q.val.val+1)):=
    (⟨CutGraphData.oneCount D,by dsimp [q];omega⟩,
      ⟨CutGraphData.twoCount D,by dsimp [q];omega⟩,
      ⟨CutGraphData.baseStableCount D,by dsimp [q];omega⟩)
  let oo : Orbits T S.val (g:=g) (n:=n):=⟨o,⟨CutGraphData.actualSkeletonRealization D⟩⟩
  obtain hb|hm:=actual_bounded_component_canonical_bad_or_marked T o C hg c.val c.property.1 c.property.2
  · have hpart:=CutGraphData.has_canonicalPartition D hr hconn
    let po : ↥(partitionOrbits T S.val p.1.val p.2.1.val p.2.2.val):=
      ⟨oo,(mem_partitionOrbits T S.val _ _ _ oo).mpr hpart⟩
    exact ⟨Sum.inl ⟨q,S,⟨p,hb⟩,po⟩,rfl⟩
  · let po : ↥(markedPartitionOrbits T S.val p.1.val p.2.1.val p.2.2.val):=
      ⟨oo,(mem_markedPartitionOrbits T S.val _ _ _ oo).mpr hm⟩
    exact ⟨Sum.inr ⟨q,S,p,po⟩,rfl⟩

def rootCover (C : ℝ) (hr : 1≤r) (hg : r+Nat.ceil C+3≤g)
    (a : Σo : T.Orbit g n r,NumericBadRoot (T.cut o) C) :
    ComplexIndex T (g:=g) (n:=n) (r:=r) × Fin (r+1) :=
  ((exists_complex_index T C hr hg a.1 a.2).choose,
    ⟨a.2.val.val,lt_of_lt_of_le a.2.val.isLt
      (WP.V5.Stage1.CarrierCut.connected_components_le (T.cut a.1) (T.cut_connected a.1))⟩)

theorem rootCover_injective (C : ℝ) (hr : 1≤r) (hg : r+Nat.ceil C+3≤g) :
    Function.Injective (rootCover T (g:=g) (n:=n) C hr hg) := by
  rintro ⟨o,c⟩ ⟨p,d⟩ he
  have ho:= (exists_complex_index T C hr hg o c).choose_spec
  have hp:= (exists_complex_index T C hr hg p d).choose_spec
  have hop : o=p:=ho.symm.trans ((congrArg (fun j=>complexOrbit T j) (congrArg Prod.fst he)).trans hp)
  subst p
  have hn : c.val.val=d.val.val:=congrArg (fun q : Fin (r+1)=>q.val) (congrArg Prod.snd he)
  have hcd : c=d:=Subtype.ext (Fin.ext hn)
  subst d
  rfl

def oldWeightedCount (W C : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑o : T.Orbit g n r,(rootWeight (T.cut o) C:ℝ≥0∞)*T.orbitSum o (cutLengthTest r W) X

theorem oldWeighted_eq_roots (W C : ℝ) (X : G.Moduli g n (fun _=>0)) :
    oldWeightedCount T (r:=r) W C X=
      ∑'a : Σo : T.Orbit g n r,NumericBadRoot (T.cut o) C,
        T.orbitSum a.1 (cutLengthTest r W) X := by
  rw [ENNReal.tsum_sigma',tsum_fintype]
  unfold oldWeightedCount
  apply Finset.sum_congr rfl
  intro o _
  rw [tsum_fintype]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,rootWeight]

/-- Cover multiplicity is at most r+1, the true connected-cut component
bound. This is deterministic arithmetic, not a supplied statistical bound. -/
theorem oldWeighted_le_families (W C : ℝ) (hr : 1≤r) (hg : r+Nat.ceil C+3≤g)
    (X : G.Moduli g n (fun _=>0)) :
    oldWeightedCount T (r:=r) W C X≤(r+1:ℕ)*
      (badCutFamilyCount T r W X+markedCutFamilyCount T r W X) := by
  rw [oldWeighted_eq_roots]
  let f : ComplexIndex T (g:=g) (n:=n) (r:=r) × Fin (r+1) → ℝ≥0∞:=
    fun a=>T.orbitSum (complexOrbit T a.1) (cutLengthTest r W) X
  have h:=ENNReal.tsum_comp_le_tsum_of_injective (rootCover_injective T C hr hg) f
  have he : (∑'a : Σo : T.Orbit g n r,NumericBadRoot (T.cut o) C,
      f (rootCover T C hr hg a))=
      ∑'a : Σo : T.Orbit g n r,NumericBadRoot (T.cut o) C,
        T.orbitSum a.1 (cutLengthTest r W) X := by
    apply tsum_congr
    intro a
    exact congrArg (fun o=>T.orbitSum o (cutLengthTest r W) X)
      (exists_complex_index T C hr hg a.1 a.2).choose_spec
  rw [he] at h
  refine h.trans_eq ?_
  rw [ENNReal.tsum_prod',tsum_fintype]
  simp only [f,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  congr 1
  rw [Fintype.sum_sum_type]
  simpa only [tsum_fintype,complexOrbit,Sum.elim_inl,Sum.elim_inr] using
    congrArg₂ (·+·) (badCutOrbitIndex_tsum_eq T W X) (markedCutOrbitIndex_tsum_eq T W X)

end WP.V5.Stage1.TrueCutExpectation
