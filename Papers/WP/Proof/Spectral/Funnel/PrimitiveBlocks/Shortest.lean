import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Algebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
universe u
variable {G:Type u} [Group G]

/-- Pure group predicate; the actual final use derives it from the genuine
hyperbolicity/trace of each primitive axis. No counting/length estimate field. -/
def NoPeripheralPower (A B g:G) : Prop :=
  ∀m:ℤ,¬IsConj g (A^m) ∧ ¬IsConj g (B^m)

lemma shortest_first_b_nonzero (A B g:G) (hp:NoPeripheralPower A B g)
    (p:Block) (xs:List Block) (h:Shortest A B g (p::xs)) : p.2≠0 := by
  intro hz
  cases xs with
  | nil =>
    exact (hp p.1).1 (by simpa only [block_product_cons,block_product_nil,
      blockElement,hz,zpow_zero,mul_one] using h.1)
  | cons q ys =>
    have he := merge_zero_b A B p q hz [] ys
    simp only [List.nil_append] at he
    have hc := h.1
    rw [he] at hc
    have hmin := h.2 ((p.1+q.1,q.2)::ys) hc
    simp only [List.length_cons] at hmin
    omega

lemma shortest_first_a_nonzero (A B g:G) (hp:NoPeripheralPower A B g)
    (p:Block) (xs:List Block) (h:Shortest A B g (p::xs)) : p.1≠0 := by
  intro hz
  rcases List.eq_nil_or_concat xs with he|⟨ys,q,he⟩
  · subst xs
    exact (hp p.2).2 (by simpa only [block_product_cons,block_product_nil,
      blockElement,hz,zpow_zero,one_mul,mul_one] using h.1)
  · have he' : xs=ys++[q] := by simpa only [List.concat_eq_append] using he
    rw [he'] at h
    have h' : Shortest A B g ([p]++(ys++[q])) := h
    have hr := shortest_rotate A B g [p] (ys++[q]) h'
    have hmerge : blockProduct A B ((ys++[q])++[p])=
        blockProduct A B (ys++[(q.1,q.2+p.2)]) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        merge_zero_a A B q p hz ys []
    have hc := hr.1
    rw [hmerge] at hc
    have hmin := hr.2 (ys++[(q.1,q.2+p.2)]) hc
    simp only [List.length_append,List.length_singleton] at hmin
    omega

/-- Any zero power in a shortest cyclic representative either merges with
its genuine cyclic neighbor or makes the entire element peripheral. -/
theorem shortest_all_nonzero (A B g:G) (hp:NoPeripheralPower A B g)
    (xs:List Block) (h:Shortest A B g xs) :
    ∀p∈xs,p.1≠0 ∧ p.2≠0 := by
  intro p hmem
  obtain ⟨ys,zs,he⟩ := List.mem_iff_append.mp hmem
  have h' : Shortest A B g (ys++p::zs) := by rw [←he];exact h
  have hr : Shortest A B g (p::(zs++ys)) := by
    simpa only [List.cons_append] using shortest_rotate A B g ys (p::zs) h'
  exact ⟨shortest_first_a_nonzero A B g hp p (zs++ys) hr,
    shortest_first_b_nonzero A B g hp p (zs++ys) hr⟩

lemma shortest_nonempty (A B g:G) (hp:NoPeripheralPower A B g)
    (xs:List Block) (h:Shortest A B g xs) : xs≠[] := by
  intro hz
  subst xs
  exact (hp 0).1 (by simpa only [block_product_nil,zpow_zero] using h.1)

/-- Existence is derived by minimization from actual group generation.
The resulting code has a positive block count and no zero integer power. -/
theorem exists_nonzero_cyclic_blocks (A B g:G) (hp:NoPeripheralPower A B g)
    (hcode:∃xs:List Block,IsConj g (blockProduct A B xs)) :
    ∃xs:List Block,xs≠[] ∧ (∀p∈xs,p.1≠0 ∧ p.2≠0) ∧
      IsConj g (blockProduct A B xs) := by
  obtain ⟨xs,h⟩ := exists_shortest A B g hcode
  exact ⟨xs,shortest_nonempty A B g hp xs h,shortest_all_nonzero A B g hp xs h,h.1⟩

end WP.V5.Spectral.PrimitiveBlocks
