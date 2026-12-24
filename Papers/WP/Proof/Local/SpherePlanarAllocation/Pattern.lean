import Papers.WP.Proof.Local.CutSlot.Budgets
import Papers.WP.Proof.Local.SlotPatternQuotient.Relabel
import Papers.WP.Proof.Local.ExteriorAllocation.Allocation

/-! The full original signed-Euler allocation on a sphere forces exactly
the singleton cap pattern. No new cap or genus classification is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereAllocation
open WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient WP.V5.ExteriorSource
variable {k : ℕ} (p : SlotPattern k) {n h a : ℕ}
  (gen cusps : {b // b∈p.blocks}→ℕ)
  (ha : p.AdmissibleAllocation 0 n h a gen cusps)

include ha in
theorem spherical_euler_rigidity :
    h=0 ∧ p.selfPairs=0 ∧ p.exteriorCount=k ∧ ∀b,gen b=0 := by
  have hs := ha.2.1
  have hb := slots_budget p
  have hnon : (0:ℤ)≤∑b,(gen b:ℤ) := Finset.sum_nonneg fun b _ => Int.natCast_nonneg _
  have hr : h=0 ∧ p.selfPairs=0 ∧ p.exteriorCount=k ∧ (∑b,(gen b:ℤ))=0 := by omega
  refine ⟨hr.1,hr.2.1,hr.2.2.1,?_⟩
  intro b
  have hm := Finset.single_le_sum (fun b _ => Int.natCast_nonneg (gen b)) (Finset.mem_univ b)
  omega

include ha in
theorem spherical_block_card_one (b : {s // s∈p.blocks}) : b.val.card=1 := by
  have hr := spherical_euler_rigidity p gen cusps ha
  have hn : p.blocks.card=k := hr.2.2.1
  have hs : (∑s∈p.blocks,s.card)=k := by
    rw [exterior_degree_sum,hr.2.1,Nat.mul_zero,Nat.sub_zero]
  have hb := b.property
  have hcard := Finset.card_erase_add_one hb
  have hsum := Finset.sum_erase_add p.blocks (fun s => s.card) hb
  have hlo : (p.blocks.erase b.val).card ≤ ∑s∈p.blocks.erase b.val,s.card := by
    calc
      _ = ∑_s∈p.blocks.erase b.val,1 := by simp only [Finset.sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun s hm =>
        Finset.card_pos.mpr (p.block_nonempty s (Finset.mem_of_mem_erase hm))
  have hbpos := Finset.card_pos.mpr (p.block_nonempty b.val hb)
  omega

include ha in
theorem spherical_cap_cusps (b : {s // s∈p.blocks}) : 2≤cusps b := by
  have hs := ha.2.2 b
  rw [(spherical_euler_rigidity p gen cusps ha).2.2.2 b,
    spherical_block_card_one p gen cusps ha b] at hs
  omega

include ha in
theorem spherical_pairs_empty : p.pairs=∅ :=
  Finset.card_eq_zero.mp (spherical_euler_rigidity p gen cusps ha).2.1

include ha in
/-- Exact original slot labels, not a cardinality-only replacement. -/
theorem spherical_blocks_eq_singletons :
    p.blocks=Finset.univ.image (fun i : Fin k => ({i}:Finset (Fin k))) := by
  have hp := spherical_pairs_empty p gen cusps ha
  ext s
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (spherical_block_card_one p gen cusps ha ⟨s,hs⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi.symm⟩
  · intro hs
    obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hs
    have hc := p.covers
    rw [hp,Finset.biUnion_empty,Finset.empty_union] at hc
    have hm : i∈p.blocks.biUnion id := by rw [hc];exact Finset.mem_univ i
    obtain ⟨b,hb,hib⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (spherical_block_card_one p gen cusps ha ⟨b,hb⟩)
    change b={j} at hj
    change i∈b at hib
    rw [hj] at hib hb
    have hij : i=j := Finset.mem_singleton.mp hib
    rw [hij]
    exact hb

include p in
theorem spherical_slot_count_pos : 0<k := by
  obtain ⟨b,hb⟩ := p.hasExterior
  obtain ⟨i,_hi⟩ := p.block_nonempty b hb
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

include ha in
/-- Any two admissible spherical records have the SAME literal singleton
partition of the SAME original slot set. No relabelling is chosen. -/
theorem spherical_pattern_unique {q : SlotPattern k} {m h' a' : ℕ}
    (gen' cusps' : {b // b∈q.blocks}→ℕ)
    (hb : q.AdmissibleAllocation 0 m h' a' gen' cusps') : p=q := by
  apply pattern_ext
  · exact (spherical_pairs_empty p gen cusps ha).trans (spherical_pairs_empty q gen' cusps' hb).symm
  · exact (spherical_blocks_eq_singletons p gen cusps ha).trans
      (spherical_blocks_eq_singletons q gen' cusps' hb).symm

end WP.V5.Stage1.SphereAllocation
