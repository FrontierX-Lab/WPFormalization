import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortFinite.Graft
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.ActualFinitePrefix

/-! This is the SAME actual marked finite tree and its existing prefix
algorithm, including cemetery and the strictly positive N-M residual. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPortFinite
open Common Common.Followup WP.V5.Brownian.BC.Geometry ComponentPruning
open TerminalStability TerminalPort FirstCut

def finiteHeadRecord (h : ℕ) (q : MarkedFiniteTree) : Option (BlackContext×Context) :=
  (actualPrefixCode h q).elim (fun _ => none) (nativePrefixRecord h)

theorem finiteHeadRecord_cemetery (h : ℕ) (q : MarkedFiniteTree)
    (hp : actualPrefixCode h q=Sum.inl ()) : finiteHeadRecord h q=none := by
  rw [finiteHeadRecord,hp]
  rfl

theorem finiteHeadRecord_live (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q=Sum.inr p) : finiteHeadRecord h q=nativePrefixRecord h p := by
  rw [finiteHeadRecord,hp]
  rfl

/-- Actual original tree, actual live marked prefix, exact N-M>0 remaining
nonroot leaves, and the original head patch/coordinates. -/
theorem actual_live_head_patch (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q=Sum.inr p) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ∃ T : AngleTree, decode q.1 q.2.1=graftPrefix h p T ∧
      T.numLeaves=q.1.numLeaves-prefixMass h p ∧ 0<T.numLeaves ∧
      prefixMass h p<q.1.numLeaves ∧
      rootHeadSeed (decode q.1 q.2.1)=rootHeadSeed (graftPrefix h p .nil) := by
  obtain ⟨T,hT,hsize,hpos,hM⟩ := actual_live_prefix_reconstruction h q p hp
  exact ⟨T,hT,hsize,hpos,hM,hT ▸ graft_rootHeadSeed_stable h p i hc T .nil⟩

/-- The same finite Code record keeps its one REAL remaining saved subtree;
no success is inferred on cemetery and no child independence is assumed. -/
theorem actual_live_saved_forest (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q=Sum.inr p) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ∃ T b r, decode q.1 q.2.1=graftPrefix h p T ∧
      T.numLeaves=q.1.numLeaves-prefixMass h p ∧ 0<T.numLeaves ∧
      prefixMass h p<q.1.numLeaves ∧ finiteHeadRecord h q=some (b,r) ∧ r≠.hole ∧
      crop (decode q.1 q.2.1)=b.fill (r.plug T) ∧
      blackPayloadAt (crop (decode q.1 q.2.1)) b.address=some (r.plug T) ∧
      (∀ a, a≠b.address → ∀ U,
        blackPayloadAt (crop (decode q.1 q.2.1)) a=blackPayloadAt (crop (graftPrefix h p U)) a) := by
  obtain ⟨T,hT,hsize,hpos,hM⟩ := actual_live_prefix_reconstruction h q p hp
  obtain ⟨b,r,hs,hr,hf,hb,ho⟩ := graft_saved_forest h p i hc
  refine ⟨T,b,r,hT,hsize,hpos,hM,?_,hr,?_,?_,?_⟩
  · exact (finiteHeadRecord_live h q p hp).trans hs
  · rw [hT]
    exact hf T
  · rw [hT]
    exact hb T
  · intro a ha U
    rw [hT]
    exact ho a ha T U

end WP.V5.Brownian.BC.TerminalPortFinite
