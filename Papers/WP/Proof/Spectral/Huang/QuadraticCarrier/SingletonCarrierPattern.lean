import Papers.WP.Proof.Spectral.Huang.FirstOrderRecords.FirstOrderKernelTerm

noncomputable section
namespace WP.V5.Spectral.QuadraticCarrierProof
open WP WP.V5.Spectral WP.V5.Spectral.RetainedProof Finset

/-- A one-slot carrier has no hidden self-pair. -/
lemma singleton_pairs_empty (p:CarrierPattern 1) : p.pairs=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have ha := p.pairs_card hA
  have hb := Finset.card_le_univ A
  simp only [Fintype.card_fin] at hb
  omega

lemma singleton_block_full (p:CarrierPattern 1)(B:p.Block) : B.val=univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro i
  obtain ⟨j,hj⟩ := p.block_nonempty B
  have hij:i=j := Subsingleton.elim _ _
  simpa only [hij] using hj

lemma singleton_blocks (p:CarrierPattern 1) : p.blocks={univ} := by
  ext A
  constructor
  · intro hA
    exact mem_singleton.mpr (singleton_block_full p ⟨A,hA⟩)
  · intro hA
    obtain ⟨B,hB⟩ := p.blocks_nonempty
    have he := singleton_block_full p ⟨B,hB⟩
    rw [mem_singleton.mp hA,←he]
    exact hB

lemma singleton_blocks_card (p:CarrierPattern 1) : p.blocks.card=1 := by
  rw [singleton_blocks,card_singleton]

lemma singleton_block_eq (p:CarrierPattern 1)(B C:p.Block) : B=C := by
  apply Subtype.ext
  rw [singleton_block_full,singleton_block_full]

lemma singleton_block_card (p:CarrierPattern 1)(B:p.Block) : B.val.card=1 := by
  rw [singleton_block_full,card_univ,Fintype.card_fin]

lemma singleton_off_empty (p:CarrierPattern 1)(S:p.Block) :
    (univ:Finset p.Block).erase S=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  exact (mem_erase.mp hB).1 (singleton_block_eq p B S)

lemma singleton_unpaired (p:CarrierPattern 1) : p.unpaired=univ := by
  change univ \ p.pairs.biUnion id=univ
  rw [singleton_pairs_empty]
  simp

/-- Exact one-slot Jacobian: there is no additional orientation, b!, or 2. -/
theorem singleton_jacobian (p:CarrierPattern 1)(x:Fin 1→ℝ) : p.jacobian x=x 0 := by
  classical
  have hp : (∏A:p.Pair,x (p.pairRepresentative A))=1 := by
    apply prod_eq_one
    intro A _hA
    have hc := p.pairs_card A.property
    have hb := Finset.card_le_univ A.val
    simp only [Fintype.card_fin] at hb
    exact False.elim (by omega)
  change (∏A:p.Pair,x (p.pairRepresentative A))*(∏i∈p.unpaired,x i)=x 0
  rw [hp,singleton_unpaired,one_mul]
  simp only [Fin.prod_univ_one]

def singletonPattern : CarrierPattern 1 :=
  ⟨(∅,{univ}),by
    classical
    unfold ValidCarrierPattern
    simp⟩

theorem singleton_pattern_unique (p q:CarrierPattern 1) : p=q := by
  apply Subtype.ext
  apply Prod.ext
  · change p.pairs=q.pairs
    rw [singleton_pairs_empty,singleton_pairs_empty]
  · change p.blocks=q.blocks
    rw [singleton_blocks,singleton_blocks]

/-- The literal actual pattern sum on one slot contains exactly one summand. -/
theorem singleton_pattern_sum (F:CarrierPattern 1→ℝ) : (∑p,F p)=F singletonPattern := by
  classical
  apply sum_eq_single singletonPattern
  · intro p _hp hne
    exact False.elim (hne (singleton_pattern_unique p singletonPattern))
  · intro hnot
    exact False.elim (hnot (mem_univ _))

end WP.V5.Spectral.QuadraticCarrierProof
